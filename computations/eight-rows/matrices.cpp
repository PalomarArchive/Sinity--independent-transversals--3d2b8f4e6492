// Seven and eight groups at maximum degree two. See README.md.
// All arithmetic is integral. Scores are six times the counting margin.
#include <algorithm>
#include <array>
#include <bit>
#include <climits>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;

constexpr int M = 8;
int n, full, ceilingOne, correction;
int loss[M], mult[M][M], remaining[M];
int value[1 << M], stamp[1 << M], serial;
int minimumGap;
long long checked;
vector<pair<int,int>> profiles[9];

constexpr int bit(int i) { return 1 << i; }
int first(int mask) { return countr_zero(unsigned(mask)); }

// The two numbers count link edges with one and two degree-one ends.
void buildProfiles() {
    for (int mask = 0; mask < 65536; ++mask) {
        int deg[8] = {};
        for (int k = 0; k < 16; ++k) if (mask & bit(k)) {
            ++deg[k / 4];
            ++deg[4 + k % 4];
        }
        if (*max_element(deg, deg + 8) > 2) continue;
        bool completeSquare = false;
        for (int i = 0; i < 4; ++i) for (int j = 0; j < i; ++j) {
            int common = (mask >> (4*i)) & (mask >> (4*j)) & 15;
            if (popcount(unsigned(common)) >= 2) completeSquare = true;
        }
        if (completeSquare) continue;
        int one = 0, two = 0;
        for (int k = 0; k < 16; ++k) if (mask & bit(k)) {
            int count = (deg[k / 4] == 1) + (deg[4 + k % 4] == 1);
            one += (count == 1);
            two += (count == 2);
        }
        auto &v = profiles[popcount(unsigned(mask))];
        if (find(v.begin(), v.end(), pair{one,two}) == v.end())
            v.emplace_back(one,two);
    }
    for (const auto &v : profiles) if (v.empty()) abort();
}

// Signed matching sum after summing the label choices in these rows.
int matching(int S) {
    if (!S) return 1;
    if (stamp[S] == serial) return value[S];
    stamp[S] = serial;
    int i = first(S), T = S ^ bit(i);
    int sum = 4 * matching(T);
    for (int z = T; z; z &= z-1) {
        int j = first(z);
        if (mult[i][j]) sum -= mult[i][j] * matching(T ^ bit(j));
    }
    return value[S] = sum;
}

void checkMatrix() {
    ++checked;
    ++serial;
    int gap = 6 * (matching(full) - 2 * bit(n));
    int penalty[M] = {};
    for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) {
        int e = mult[i][j];
        if (!e) continue;
        int base = full ^ bit(i) ^ bit(j);
        int single = ceilingOne, both = 2 * ceilingOne;
        for (int s = base; s; s &= s-1) {
            int k = first(s);
            if (!mult[i][k] && !mult[j][k]) continue;
            int c = matching(base ^ bit(k));
            single = min(single, 3*c);
            if (!mult[i][k]) continue;
            for (int t = base; t; t &= t-1) {
                int l = first(t);
                if (!mult[j][l]) continue;
                if (k == l) {
                    both = min({both, 6*c, 4*c});
                } else {
                    int h = matching(base ^ bit(l));
                    int path = matching(base ^ bit(k) ^ bit(l)) + correction;
                    both = min(both, 3*c + 3*h - 6*path);
                }
            }
        }
        both = min(both, single + ceilingOne);
        int extra = INT_MAX;
        for (auto [u,v] : profiles[e]) extra = min(extra, single*u + both*v);
        gap += extra;
        int drop = max(single, both - single);
        penalty[i] = max(penalty[i], drop);
        penalty[j] = max(penalty[j], drop);
    }
    for (int i = 0; i < n; ++i) gap -= penalty[i] * loss[i];
    if (gap <= 0) {
        cerr << "Insufficient margin " << gap << " at n=" << n << endl;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) cerr << mult[i][j] << ' ';
            cerr << endl;
        }
        exit(EXIT_FAILURE);
    }
    minimumGap = min(minimumGap, gap);
}

// Process the upper triangle row by row. Among unprocessed columns
// of equal deficit and identical earlier entries, sort the next entry.
void generate(int i, int j) {
    if (i == n-1) {
        if (!remaining[i]) checkMatrix();
        return;
    }
    if (j == n) {
        if (!remaining[i]) generate(i+1, i+2);
        return;
    }
    int lo = j == n-1 ? remaining[i] : 0;
    int hi = min(remaining[i], remaining[j]);
    if (j > i+1 && loss[j-1] == loss[j]) {
        int k = 0;
        while (k < i && mult[k][j-1] == mult[k][j]) ++k;
        if (k == i) hi = min(hi, mult[i][j-1]);
    }
    if (i && loss[0] == 0) hi = min(hi, mult[0][1]);
    for (int x = hi; x >= lo; --x) {
        mult[i][j] = mult[j][i] = x;
        remaining[i] -= x;
        remaining[j] -= x;
        generate(i, j+1);
        remaining[i] += x;
        remaining[j] += x;
    }
}

int main() {
    buildProfiles();
    long long total = 0;
    for (n = 3; n <= M; ++n) {
        full = bit(n)-1;
        ceilingOne = 3 * bit(2*n-6);
        correction = n == 8 ? 13 : (n == 7 ? 1 : 0);
        for (auto [x,y] : vector<pair<int,int>>{{0,0},{1,1},{2,0}}) {
            checked = 0;
            minimumGap = INT_MAX;
            loss[0] = x;
            loss[1] = y;
            fill_n(remaining, n, 8);
            remaining[0] -= x;
            remaining[1] -= y;
            generate(0, 1);
            if (!checked) abort();
            total += checked;
            cout << n << "  (" << x << "," << y << ")  " << checked
                 << "  " << minimumGap << endl;
        }
    }
    cout << total << " matrix checks passed." << endl;
}
