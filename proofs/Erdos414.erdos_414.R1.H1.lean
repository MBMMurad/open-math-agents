import OMAReductions.R_Erdos414_erdos_414_R1

/-!
# Erdos414.erdos_414.R1.H1: every start `n ≤ 200` meets the orbit of `1`

`h n = n + τ(n)`. The orbit of `1` is `1, 2, 4, 7, 9, 12, 18, …, 238, 246` (indices 0 to 38).
Each start `n ≤ 200` reaches a member of that orbit after a few steps. The proof records the single
steps `h a = b` it uses (218 of them, all arguments at most 238, each checked by the kernel),
then chains them: `o_k` gives `h^[k] 1`, and `m_a` gives a meeting pair `(i, j)` for each node `a`.
-/

namespace OMA.R414H1

open Erdos414

theorem step {a b : ℕ} (hab : h a = b) (hb : ∃ i j : ℕ, h^[i] b = h^[j] 1) :
    ∃ i j : ℕ, h^[i] a = h^[j] 1 := by
  obtain ⟨i, j, e⟩ := hb
  exact ⟨i + 1, j, by rw [Function.iterate_succ_apply, hab, e]⟩

theorem base {a j : ℕ} (hj : h^[j] 1 = a) : ∃ i j : ℕ, h^[i] a = h^[j] 1 :=
  ⟨0, j, by rw [Function.iterate_zero_apply, hj]⟩

theorem e1 : h 1 = 2 := by decide +kernel
theorem e2 : h 2 = 4 := by decide +kernel
theorem e3 : h 3 = 5 := by decide +kernel
theorem e4 : h 4 = 7 := by decide +kernel
theorem e5 : h 5 = 7 := by decide +kernel
theorem e6 : h 6 = 10 := by decide +kernel
theorem e7 : h 7 = 9 := by decide +kernel
theorem e8 : h 8 = 12 := by decide +kernel
theorem e9 : h 9 = 12 := by decide +kernel
theorem e10 : h 10 = 14 := by decide +kernel
theorem e11 : h 11 = 13 := by decide +kernel
theorem e12 : h 12 = 18 := by decide +kernel
theorem e13 : h 13 = 15 := by decide +kernel
theorem e14 : h 14 = 18 := by decide +kernel
theorem e15 : h 15 = 19 := by decide +kernel
theorem e16 : h 16 = 21 := by decide +kernel
theorem e17 : h 17 = 19 := by decide +kernel
theorem e18 : h 18 = 24 := by decide +kernel
theorem e19 : h 19 = 21 := by decide +kernel
theorem e20 : h 20 = 26 := by decide +kernel
theorem e21 : h 21 = 25 := by decide +kernel
theorem e22 : h 22 = 26 := by decide +kernel
theorem e23 : h 23 = 25 := by decide +kernel
theorem e24 : h 24 = 32 := by decide +kernel
theorem e25 : h 25 = 28 := by decide +kernel
theorem e26 : h 26 = 30 := by decide +kernel
theorem e27 : h 27 = 31 := by decide +kernel
theorem e28 : h 28 = 34 := by decide +kernel
theorem e29 : h 29 = 31 := by decide +kernel
theorem e30 : h 30 = 38 := by decide +kernel
theorem e31 : h 31 = 33 := by decide +kernel
theorem e32 : h 32 = 38 := by decide +kernel
theorem e33 : h 33 = 37 := by decide +kernel
theorem e34 : h 34 = 38 := by decide +kernel
theorem e35 : h 35 = 39 := by decide +kernel
theorem e36 : h 36 = 45 := by decide +kernel
theorem e37 : h 37 = 39 := by decide +kernel
theorem e38 : h 38 = 42 := by decide +kernel
theorem e39 : h 39 = 43 := by decide +kernel
theorem e40 : h 40 = 48 := by decide +kernel
theorem e41 : h 41 = 43 := by decide +kernel
theorem e42 : h 42 = 50 := by decide +kernel
theorem e43 : h 43 = 45 := by decide +kernel
theorem e44 : h 44 = 50 := by decide +kernel
theorem e45 : h 45 = 51 := by decide +kernel
theorem e46 : h 46 = 50 := by decide +kernel
theorem e47 : h 47 = 49 := by decide +kernel
theorem e48 : h 48 = 58 := by decide +kernel
theorem e49 : h 49 = 52 := by decide +kernel
theorem e50 : h 50 = 56 := by decide +kernel
theorem e51 : h 51 = 55 := by decide +kernel
theorem e52 : h 52 = 58 := by decide +kernel
theorem e53 : h 53 = 55 := by decide +kernel
theorem e54 : h 54 = 62 := by decide +kernel
theorem e55 : h 55 = 59 := by decide +kernel
theorem e56 : h 56 = 64 := by decide +kernel
theorem e57 : h 57 = 61 := by decide +kernel
theorem e58 : h 58 = 62 := by decide +kernel
theorem e59 : h 59 = 61 := by decide +kernel
theorem e60 : h 60 = 72 := by decide +kernel
theorem e61 : h 61 = 63 := by decide +kernel
theorem e62 : h 62 = 66 := by decide +kernel
theorem e63 : h 63 = 69 := by decide +kernel
theorem e64 : h 64 = 71 := by decide +kernel
theorem e65 : h 65 = 69 := by decide +kernel
theorem e66 : h 66 = 74 := by decide +kernel
theorem e67 : h 67 = 69 := by decide +kernel
theorem e68 : h 68 = 74 := by decide +kernel
theorem e69 : h 69 = 73 := by decide +kernel
theorem e70 : h 70 = 78 := by decide +kernel
theorem e71 : h 71 = 73 := by decide +kernel
theorem e72 : h 72 = 84 := by decide +kernel
theorem e73 : h 73 = 75 := by decide +kernel
theorem e74 : h 74 = 78 := by decide +kernel
theorem e75 : h 75 = 81 := by decide +kernel
theorem e76 : h 76 = 82 := by decide +kernel
theorem e77 : h 77 = 81 := by decide +kernel
theorem e78 : h 78 = 86 := by decide +kernel
theorem e79 : h 79 = 81 := by decide +kernel
theorem e80 : h 80 = 90 := by decide +kernel
theorem e81 : h 81 = 86 := by decide +kernel
theorem e82 : h 82 = 86 := by decide +kernel
theorem e83 : h 83 = 85 := by decide +kernel
theorem e84 : h 84 = 96 := by decide +kernel
theorem e85 : h 85 = 89 := by decide +kernel
theorem e86 : h 86 = 90 := by decide +kernel
theorem e87 : h 87 = 91 := by decide +kernel
theorem e88 : h 88 = 96 := by decide +kernel
theorem e89 : h 89 = 91 := by decide +kernel
theorem e90 : h 90 = 102 := by decide +kernel
theorem e91 : h 91 = 95 := by decide +kernel
theorem e92 : h 92 = 98 := by decide +kernel
theorem e93 : h 93 = 97 := by decide +kernel
theorem e94 : h 94 = 98 := by decide +kernel
theorem e95 : h 95 = 99 := by decide +kernel
theorem e96 : h 96 = 108 := by decide +kernel
theorem e97 : h 97 = 99 := by decide +kernel
theorem e98 : h 98 = 104 := by decide +kernel
theorem e99 : h 99 = 105 := by decide +kernel
theorem e100 : h 100 = 109 := by decide +kernel
theorem e101 : h 101 = 103 := by decide +kernel
theorem e102 : h 102 = 110 := by decide +kernel
theorem e103 : h 103 = 105 := by decide +kernel
theorem e104 : h 104 = 112 := by decide +kernel
theorem e105 : h 105 = 113 := by decide +kernel
theorem e106 : h 106 = 110 := by decide +kernel
theorem e107 : h 107 = 109 := by decide +kernel
theorem e108 : h 108 = 120 := by decide +kernel
theorem e109 : h 109 = 111 := by decide +kernel
theorem e110 : h 110 = 118 := by decide +kernel
theorem e111 : h 111 = 115 := by decide +kernel
theorem e112 : h 112 = 122 := by decide +kernel
theorem e113 : h 113 = 115 := by decide +kernel
theorem e114 : h 114 = 122 := by decide +kernel
theorem e115 : h 115 = 119 := by decide +kernel
theorem e116 : h 116 = 122 := by decide +kernel
theorem e117 : h 117 = 123 := by decide +kernel
theorem e118 : h 118 = 122 := by decide +kernel
theorem e119 : h 119 = 123 := by decide +kernel
theorem e120 : h 120 = 136 := by decide +kernel
theorem e121 : h 121 = 124 := by decide +kernel
theorem e122 : h 122 = 126 := by decide +kernel
theorem e123 : h 123 = 127 := by decide +kernel
theorem e124 : h 124 = 130 := by decide +kernel
theorem e125 : h 125 = 129 := by decide +kernel
theorem e126 : h 126 = 138 := by decide +kernel
theorem e127 : h 127 = 129 := by decide +kernel
theorem e128 : h 128 = 136 := by decide +kernel
theorem e129 : h 129 = 133 := by decide +kernel
theorem e130 : h 130 = 138 := by decide +kernel
theorem e131 : h 131 = 133 := by decide +kernel
theorem e132 : h 132 = 144 := by decide +kernel
theorem e133 : h 133 = 137 := by decide +kernel
theorem e134 : h 134 = 138 := by decide +kernel
theorem e135 : h 135 = 143 := by decide +kernel
theorem e136 : h 136 = 144 := by decide +kernel
theorem e137 : h 137 = 139 := by decide +kernel
theorem e138 : h 138 = 146 := by decide +kernel
theorem e139 : h 139 = 141 := by decide +kernel
theorem e140 : h 140 = 152 := by decide +kernel
theorem e141 : h 141 = 145 := by decide +kernel
theorem e142 : h 142 = 146 := by decide +kernel
theorem e143 : h 143 = 147 := by decide +kernel
theorem e144 : h 144 = 159 := by decide +kernel
theorem e145 : h 145 = 149 := by decide +kernel
theorem e146 : h 146 = 150 := by decide +kernel
theorem e147 : h 147 = 153 := by decide +kernel
theorem e148 : h 148 = 154 := by decide +kernel
theorem e149 : h 149 = 151 := by decide +kernel
theorem e150 : h 150 = 162 := by decide +kernel
theorem e151 : h 151 = 153 := by decide +kernel
theorem e152 : h 152 = 160 := by decide +kernel
theorem e153 : h 153 = 159 := by decide +kernel
theorem e154 : h 154 = 162 := by decide +kernel
theorem e155 : h 155 = 159 := by decide +kernel
theorem e156 : h 156 = 168 := by decide +kernel
theorem e157 : h 157 = 159 := by decide +kernel
theorem e158 : h 158 = 162 := by decide +kernel
theorem e159 : h 159 = 163 := by decide +kernel
theorem e160 : h 160 = 172 := by decide +kernel
theorem e161 : h 161 = 165 := by decide +kernel
theorem e162 : h 162 = 172 := by decide +kernel
theorem e163 : h 163 = 165 := by decide +kernel
theorem e164 : h 164 = 170 := by decide +kernel
theorem e165 : h 165 = 173 := by decide +kernel
theorem e166 : h 166 = 170 := by decide +kernel
theorem e167 : h 167 = 169 := by decide +kernel
theorem e168 : h 168 = 184 := by decide +kernel
theorem e169 : h 169 = 172 := by decide +kernel
theorem e170 : h 170 = 178 := by decide +kernel
theorem e171 : h 171 = 177 := by decide +kernel
theorem e172 : h 172 = 178 := by decide +kernel
theorem e173 : h 173 = 175 := by decide +kernel
theorem e174 : h 174 = 182 := by decide +kernel
theorem e175 : h 175 = 181 := by decide +kernel
theorem e176 : h 176 = 186 := by decide +kernel
theorem e177 : h 177 = 181 := by decide +kernel
theorem e178 : h 178 = 182 := by decide +kernel
theorem e179 : h 179 = 181 := by decide +kernel
theorem e180 : h 180 = 198 := by decide +kernel
theorem e181 : h 181 = 183 := by decide +kernel
theorem e182 : h 182 = 190 := by decide +kernel
theorem e183 : h 183 = 187 := by decide +kernel
theorem e184 : h 184 = 192 := by decide +kernel
theorem e185 : h 185 = 189 := by decide +kernel
theorem e186 : h 186 = 194 := by decide +kernel
theorem e187 : h 187 = 191 := by decide +kernel
theorem e188 : h 188 = 194 := by decide +kernel
theorem e189 : h 189 = 197 := by decide +kernel
theorem e190 : h 190 = 198 := by decide +kernel
theorem e191 : h 191 = 193 := by decide +kernel
theorem e192 : h 192 = 206 := by decide +kernel
theorem e193 : h 193 = 195 := by decide +kernel
theorem e194 : h 194 = 198 := by decide +kernel
theorem e195 : h 195 = 203 := by decide +kernel
theorem e196 : h 196 = 205 := by decide +kernel
theorem e197 : h 197 = 199 := by decide +kernel
theorem e198 : h 198 = 210 := by decide +kernel
theorem e199 : h 199 = 201 := by decide +kernel
theorem e200 : h 200 = 212 := by decide +kernel
theorem e201 : h 201 = 205 := by decide +kernel
theorem e203 : h 203 = 207 := by decide +kernel
theorem e205 : h 205 = 209 := by decide +kernel
theorem e206 : h 206 = 210 := by decide +kernel
theorem e207 : h 207 = 213 := by decide +kernel
theorem e209 : h 209 = 213 := by decide +kernel
theorem e210 : h 210 = 226 := by decide +kernel
theorem e212 : h 212 = 218 := by decide +kernel
theorem e213 : h 213 = 217 := by decide +kernel
theorem e217 : h 217 = 221 := by decide +kernel
theorem e218 : h 218 = 222 := by decide +kernel
theorem e221 : h 221 = 225 := by decide +kernel
theorem e222 : h 222 = 230 := by decide +kernel
theorem e225 : h 225 = 234 := by decide +kernel
theorem e226 : h 226 = 230 := by decide +kernel
theorem e230 : h 230 = 238 := by decide +kernel
theorem e234 : h 234 = 246 := by decide +kernel
theorem e238 : h 238 = 246 := by decide +kernel

theorem o0 : h^[0] 1 = 1 := rfl
theorem o1 : h^[1] 1 = 2 := by rw [Function.iterate_succ_apply', o0, e1]
theorem o2 : h^[2] 1 = 4 := by rw [Function.iterate_succ_apply', o1, e2]
theorem o3 : h^[3] 1 = 7 := by rw [Function.iterate_succ_apply', o2, e4]
theorem o4 : h^[4] 1 = 9 := by rw [Function.iterate_succ_apply', o3, e7]
theorem o5 : h^[5] 1 = 12 := by rw [Function.iterate_succ_apply', o4, e9]
theorem o6 : h^[6] 1 = 18 := by rw [Function.iterate_succ_apply', o5, e12]
theorem o7 : h^[7] 1 = 24 := by rw [Function.iterate_succ_apply', o6, e18]
theorem o8 : h^[8] 1 = 32 := by rw [Function.iterate_succ_apply', o7, e24]
theorem o9 : h^[9] 1 = 38 := by rw [Function.iterate_succ_apply', o8, e32]
theorem o10 : h^[10] 1 = 42 := by rw [Function.iterate_succ_apply', o9, e38]
theorem o11 : h^[11] 1 = 50 := by rw [Function.iterate_succ_apply', o10, e42]
theorem o12 : h^[12] 1 = 56 := by rw [Function.iterate_succ_apply', o11, e50]
theorem o13 : h^[13] 1 = 64 := by rw [Function.iterate_succ_apply', o12, e56]
theorem o14 : h^[14] 1 = 71 := by rw [Function.iterate_succ_apply', o13, e64]
theorem o15 : h^[15] 1 = 73 := by rw [Function.iterate_succ_apply', o14, e71]
theorem o16 : h^[16] 1 = 75 := by rw [Function.iterate_succ_apply', o15, e73]
theorem o17 : h^[17] 1 = 81 := by rw [Function.iterate_succ_apply', o16, e75]
theorem o18 : h^[18] 1 = 86 := by rw [Function.iterate_succ_apply', o17, e81]
theorem o19 : h^[19] 1 = 90 := by rw [Function.iterate_succ_apply', o18, e86]
theorem o20 : h^[20] 1 = 102 := by rw [Function.iterate_succ_apply', o19, e90]
theorem o21 : h^[21] 1 = 110 := by rw [Function.iterate_succ_apply', o20, e102]
theorem o22 : h^[22] 1 = 118 := by rw [Function.iterate_succ_apply', o21, e110]
theorem o23 : h^[23] 1 = 122 := by rw [Function.iterate_succ_apply', o22, e118]
theorem o24 : h^[24] 1 = 126 := by rw [Function.iterate_succ_apply', o23, e122]
theorem o25 : h^[25] 1 = 138 := by rw [Function.iterate_succ_apply', o24, e126]
theorem o26 : h^[26] 1 = 146 := by rw [Function.iterate_succ_apply', o25, e138]
theorem o27 : h^[27] 1 = 150 := by rw [Function.iterate_succ_apply', o26, e146]
theorem o28 : h^[28] 1 = 162 := by rw [Function.iterate_succ_apply', o27, e150]
theorem o29 : h^[29] 1 = 172 := by rw [Function.iterate_succ_apply', o28, e162]
theorem o30 : h^[30] 1 = 178 := by rw [Function.iterate_succ_apply', o29, e172]
theorem o31 : h^[31] 1 = 182 := by rw [Function.iterate_succ_apply', o30, e178]
theorem o32 : h^[32] 1 = 190 := by rw [Function.iterate_succ_apply', o31, e182]
theorem o33 : h^[33] 1 = 198 := by rw [Function.iterate_succ_apply', o32, e190]
theorem o34 : h^[34] 1 = 210 := by rw [Function.iterate_succ_apply', o33, e198]
theorem o35 : h^[35] 1 = 226 := by rw [Function.iterate_succ_apply', o34, e210]
theorem o36 : h^[36] 1 = 230 := by rw [Function.iterate_succ_apply', o35, e226]
theorem o37 : h^[37] 1 = 238 := by rw [Function.iterate_succ_apply', o36, e230]
theorem o38 : h^[38] 1 = 246 := by rw [Function.iterate_succ_apply', o37, e238]

theorem m1 : ∃ i j : ℕ, h^[i] 1 = h^[j] 1 := base o0
theorem m2 : ∃ i j : ℕ, h^[i] 2 = h^[j] 1 := base o1
theorem m7 : ∃ i j : ℕ, h^[i] 7 = h^[j] 1 := base o3
theorem m5 : ∃ i j : ℕ, h^[i] 5 = h^[j] 1 := step e5 m7
theorem m3 : ∃ i j : ℕ, h^[i] 3 = h^[j] 1 := step e3 m5
theorem m4 : ∃ i j : ℕ, h^[i] 4 = h^[j] 1 := base o2
theorem m18 : ∃ i j : ℕ, h^[i] 18 = h^[j] 1 := base o6
theorem m14 : ∃ i j : ℕ, h^[i] 14 = h^[j] 1 := step e14 m18
theorem m10 : ∃ i j : ℕ, h^[i] 10 = h^[j] 1 := step e10 m14
theorem m6 : ∃ i j : ℕ, h^[i] 6 = h^[j] 1 := step e6 m10
theorem m12 : ∃ i j : ℕ, h^[i] 12 = h^[j] 1 := base o5
theorem m8 : ∃ i j : ℕ, h^[i] 8 = h^[j] 1 := step e8 m12
theorem m9 : ∃ i j : ℕ, h^[i] 9 = h^[j] 1 := base o4
theorem m38 : ∃ i j : ℕ, h^[i] 38 = h^[j] 1 := base o9
theorem m34 : ∃ i j : ℕ, h^[i] 34 = h^[j] 1 := step e34 m38
theorem m28 : ∃ i j : ℕ, h^[i] 28 = h^[j] 1 := step e28 m34
theorem m25 : ∃ i j : ℕ, h^[i] 25 = h^[j] 1 := step e25 m28
theorem m21 : ∃ i j : ℕ, h^[i] 21 = h^[j] 1 := step e21 m25
theorem m19 : ∃ i j : ℕ, h^[i] 19 = h^[j] 1 := step e19 m21
theorem m15 : ∃ i j : ℕ, h^[i] 15 = h^[j] 1 := step e15 m19
theorem m13 : ∃ i j : ℕ, h^[i] 13 = h^[j] 1 := step e13 m15
theorem m11 : ∃ i j : ℕ, h^[i] 11 = h^[j] 1 := step e11 m13
theorem m16 : ∃ i j : ℕ, h^[i] 16 = h^[j] 1 := step e16 m21
theorem m17 : ∃ i j : ℕ, h^[i] 17 = h^[j] 1 := step e17 m19
theorem m30 : ∃ i j : ℕ, h^[i] 30 = h^[j] 1 := step e30 m38
theorem m26 : ∃ i j : ℕ, h^[i] 26 = h^[j] 1 := step e26 m30
theorem m20 : ∃ i j : ℕ, h^[i] 20 = h^[j] 1 := step e20 m26
theorem m22 : ∃ i j : ℕ, h^[i] 22 = h^[j] 1 := step e22 m26
theorem m23 : ∃ i j : ℕ, h^[i] 23 = h^[j] 1 := step e23 m25
theorem m24 : ∃ i j : ℕ, h^[i] 24 = h^[j] 1 := base o7
theorem m73 : ∃ i j : ℕ, h^[i] 73 = h^[j] 1 := base o15
theorem m69 : ∃ i j : ℕ, h^[i] 69 = h^[j] 1 := step e69 m73
theorem m63 : ∃ i j : ℕ, h^[i] 63 = h^[j] 1 := step e63 m69
theorem m61 : ∃ i j : ℕ, h^[i] 61 = h^[j] 1 := step e61 m63
theorem m59 : ∃ i j : ℕ, h^[i] 59 = h^[j] 1 := step e59 m61
theorem m55 : ∃ i j : ℕ, h^[i] 55 = h^[j] 1 := step e55 m59
theorem m51 : ∃ i j : ℕ, h^[i] 51 = h^[j] 1 := step e51 m55
theorem m45 : ∃ i j : ℕ, h^[i] 45 = h^[j] 1 := step e45 m51
theorem m43 : ∃ i j : ℕ, h^[i] 43 = h^[j] 1 := step e43 m45
theorem m39 : ∃ i j : ℕ, h^[i] 39 = h^[j] 1 := step e39 m43
theorem m37 : ∃ i j : ℕ, h^[i] 37 = h^[j] 1 := step e37 m39
theorem m33 : ∃ i j : ℕ, h^[i] 33 = h^[j] 1 := step e33 m37
theorem m31 : ∃ i j : ℕ, h^[i] 31 = h^[j] 1 := step e31 m33
theorem m27 : ∃ i j : ℕ, h^[i] 27 = h^[j] 1 := step e27 m31
theorem m29 : ∃ i j : ℕ, h^[i] 29 = h^[j] 1 := step e29 m31
theorem m32 : ∃ i j : ℕ, h^[i] 32 = h^[j] 1 := base o8
theorem m35 : ∃ i j : ℕ, h^[i] 35 = h^[j] 1 := step e35 m39
theorem m36 : ∃ i j : ℕ, h^[i] 36 = h^[j] 1 := step e36 m45
theorem m86 : ∃ i j : ℕ, h^[i] 86 = h^[j] 1 := base o18
theorem m78 : ∃ i j : ℕ, h^[i] 78 = h^[j] 1 := step e78 m86
theorem m74 : ∃ i j : ℕ, h^[i] 74 = h^[j] 1 := step e74 m78
theorem m66 : ∃ i j : ℕ, h^[i] 66 = h^[j] 1 := step e66 m74
theorem m62 : ∃ i j : ℕ, h^[i] 62 = h^[j] 1 := step e62 m66
theorem m58 : ∃ i j : ℕ, h^[i] 58 = h^[j] 1 := step e58 m62
theorem m48 : ∃ i j : ℕ, h^[i] 48 = h^[j] 1 := step e48 m58
theorem m40 : ∃ i j : ℕ, h^[i] 40 = h^[j] 1 := step e40 m48
theorem m41 : ∃ i j : ℕ, h^[i] 41 = h^[j] 1 := step e41 m43
theorem m42 : ∃ i j : ℕ, h^[i] 42 = h^[j] 1 := base o10
theorem m50 : ∃ i j : ℕ, h^[i] 50 = h^[j] 1 := base o11
theorem m44 : ∃ i j : ℕ, h^[i] 44 = h^[j] 1 := step e44 m50
theorem m46 : ∃ i j : ℕ, h^[i] 46 = h^[j] 1 := step e46 m50
theorem m52 : ∃ i j : ℕ, h^[i] 52 = h^[j] 1 := step e52 m58
theorem m49 : ∃ i j : ℕ, h^[i] 49 = h^[j] 1 := step e49 m52
theorem m47 : ∃ i j : ℕ, h^[i] 47 = h^[j] 1 := step e47 m49
theorem m53 : ∃ i j : ℕ, h^[i] 53 = h^[j] 1 := step e53 m55
theorem m54 : ∃ i j : ℕ, h^[i] 54 = h^[j] 1 := step e54 m62
theorem m56 : ∃ i j : ℕ, h^[i] 56 = h^[j] 1 := base o12
theorem m57 : ∃ i j : ℕ, h^[i] 57 = h^[j] 1 := step e57 m61
theorem m246 : ∃ i j : ℕ, h^[i] 246 = h^[j] 1 := base o38
theorem m234 : ∃ i j : ℕ, h^[i] 234 = h^[j] 1 := step e234 m246
theorem m225 : ∃ i j : ℕ, h^[i] 225 = h^[j] 1 := step e225 m234
theorem m221 : ∃ i j : ℕ, h^[i] 221 = h^[j] 1 := step e221 m225
theorem m217 : ∃ i j : ℕ, h^[i] 217 = h^[j] 1 := step e217 m221
theorem m213 : ∃ i j : ℕ, h^[i] 213 = h^[j] 1 := step e213 m217
theorem m207 : ∃ i j : ℕ, h^[i] 207 = h^[j] 1 := step e207 m213
theorem m203 : ∃ i j : ℕ, h^[i] 203 = h^[j] 1 := step e203 m207
theorem m195 : ∃ i j : ℕ, h^[i] 195 = h^[j] 1 := step e195 m203
theorem m193 : ∃ i j : ℕ, h^[i] 193 = h^[j] 1 := step e193 m195
theorem m191 : ∃ i j : ℕ, h^[i] 191 = h^[j] 1 := step e191 m193
theorem m187 : ∃ i j : ℕ, h^[i] 187 = h^[j] 1 := step e187 m191
theorem m183 : ∃ i j : ℕ, h^[i] 183 = h^[j] 1 := step e183 m187
theorem m181 : ∃ i j : ℕ, h^[i] 181 = h^[j] 1 := step e181 m183
theorem m175 : ∃ i j : ℕ, h^[i] 175 = h^[j] 1 := step e175 m181
theorem m173 : ∃ i j : ℕ, h^[i] 173 = h^[j] 1 := step e173 m175
theorem m165 : ∃ i j : ℕ, h^[i] 165 = h^[j] 1 := step e165 m173
theorem m163 : ∃ i j : ℕ, h^[i] 163 = h^[j] 1 := step e163 m165
theorem m159 : ∃ i j : ℕ, h^[i] 159 = h^[j] 1 := step e159 m163
theorem m144 : ∃ i j : ℕ, h^[i] 144 = h^[j] 1 := step e144 m159
theorem m136 : ∃ i j : ℕ, h^[i] 136 = h^[j] 1 := step e136 m144
theorem m120 : ∃ i j : ℕ, h^[i] 120 = h^[j] 1 := step e120 m136
theorem m108 : ∃ i j : ℕ, h^[i] 108 = h^[j] 1 := step e108 m120
theorem m96 : ∃ i j : ℕ, h^[i] 96 = h^[j] 1 := step e96 m108
theorem m84 : ∃ i j : ℕ, h^[i] 84 = h^[j] 1 := step e84 m96
theorem m72 : ∃ i j : ℕ, h^[i] 72 = h^[j] 1 := step e72 m84
theorem m60 : ∃ i j : ℕ, h^[i] 60 = h^[j] 1 := step e60 m72
theorem m64 : ∃ i j : ℕ, h^[i] 64 = h^[j] 1 := base o13
theorem m65 : ∃ i j : ℕ, h^[i] 65 = h^[j] 1 := step e65 m69
theorem m67 : ∃ i j : ℕ, h^[i] 67 = h^[j] 1 := step e67 m69
theorem m68 : ∃ i j : ℕ, h^[i] 68 = h^[j] 1 := step e68 m74
theorem m70 : ∃ i j : ℕ, h^[i] 70 = h^[j] 1 := step e70 m78
theorem m71 : ∃ i j : ℕ, h^[i] 71 = h^[j] 1 := base o14
theorem m75 : ∃ i j : ℕ, h^[i] 75 = h^[j] 1 := base o16
theorem m82 : ∃ i j : ℕ, h^[i] 82 = h^[j] 1 := step e82 m86
theorem m76 : ∃ i j : ℕ, h^[i] 76 = h^[j] 1 := step e76 m82
theorem m81 : ∃ i j : ℕ, h^[i] 81 = h^[j] 1 := base o17
theorem m77 : ∃ i j : ℕ, h^[i] 77 = h^[j] 1 := step e77 m81
theorem m79 : ∃ i j : ℕ, h^[i] 79 = h^[j] 1 := step e79 m81
theorem m90 : ∃ i j : ℕ, h^[i] 90 = h^[j] 1 := base o19
theorem m80 : ∃ i j : ℕ, h^[i] 80 = h^[j] 1 := step e80 m90
theorem m153 : ∃ i j : ℕ, h^[i] 153 = h^[j] 1 := step e153 m159
theorem m151 : ∃ i j : ℕ, h^[i] 151 = h^[j] 1 := step e151 m153
theorem m149 : ∃ i j : ℕ, h^[i] 149 = h^[j] 1 := step e149 m151
theorem m145 : ∃ i j : ℕ, h^[i] 145 = h^[j] 1 := step e145 m149
theorem m141 : ∃ i j : ℕ, h^[i] 141 = h^[j] 1 := step e141 m145
theorem m139 : ∃ i j : ℕ, h^[i] 139 = h^[j] 1 := step e139 m141
theorem m137 : ∃ i j : ℕ, h^[i] 137 = h^[j] 1 := step e137 m139
theorem m133 : ∃ i j : ℕ, h^[i] 133 = h^[j] 1 := step e133 m137
theorem m129 : ∃ i j : ℕ, h^[i] 129 = h^[j] 1 := step e129 m133
theorem m127 : ∃ i j : ℕ, h^[i] 127 = h^[j] 1 := step e127 m129
theorem m123 : ∃ i j : ℕ, h^[i] 123 = h^[j] 1 := step e123 m127
theorem m119 : ∃ i j : ℕ, h^[i] 119 = h^[j] 1 := step e119 m123
theorem m115 : ∃ i j : ℕ, h^[i] 115 = h^[j] 1 := step e115 m119
theorem m113 : ∃ i j : ℕ, h^[i] 113 = h^[j] 1 := step e113 m115
theorem m105 : ∃ i j : ℕ, h^[i] 105 = h^[j] 1 := step e105 m113
theorem m99 : ∃ i j : ℕ, h^[i] 99 = h^[j] 1 := step e99 m105
theorem m95 : ∃ i j : ℕ, h^[i] 95 = h^[j] 1 := step e95 m99
theorem m91 : ∃ i j : ℕ, h^[i] 91 = h^[j] 1 := step e91 m95
theorem m89 : ∃ i j : ℕ, h^[i] 89 = h^[j] 1 := step e89 m91
theorem m85 : ∃ i j : ℕ, h^[i] 85 = h^[j] 1 := step e85 m89
theorem m83 : ∃ i j : ℕ, h^[i] 83 = h^[j] 1 := step e83 m85
theorem m87 : ∃ i j : ℕ, h^[i] 87 = h^[j] 1 := step e87 m91
theorem m88 : ∃ i j : ℕ, h^[i] 88 = h^[j] 1 := step e88 m96
theorem m122 : ∃ i j : ℕ, h^[i] 122 = h^[j] 1 := base o23
theorem m112 : ∃ i j : ℕ, h^[i] 112 = h^[j] 1 := step e112 m122
theorem m104 : ∃ i j : ℕ, h^[i] 104 = h^[j] 1 := step e104 m112
theorem m98 : ∃ i j : ℕ, h^[i] 98 = h^[j] 1 := step e98 m104
theorem m92 : ∃ i j : ℕ, h^[i] 92 = h^[j] 1 := step e92 m98
theorem m97 : ∃ i j : ℕ, h^[i] 97 = h^[j] 1 := step e97 m99
theorem m93 : ∃ i j : ℕ, h^[i] 93 = h^[j] 1 := step e93 m97
theorem m94 : ∃ i j : ℕ, h^[i] 94 = h^[j] 1 := step e94 m98
theorem m111 : ∃ i j : ℕ, h^[i] 111 = h^[j] 1 := step e111 m115
theorem m109 : ∃ i j : ℕ, h^[i] 109 = h^[j] 1 := step e109 m111
theorem m100 : ∃ i j : ℕ, h^[i] 100 = h^[j] 1 := step e100 m109
theorem m103 : ∃ i j : ℕ, h^[i] 103 = h^[j] 1 := step e103 m105
theorem m101 : ∃ i j : ℕ, h^[i] 101 = h^[j] 1 := step e101 m103
theorem m102 : ∃ i j : ℕ, h^[i] 102 = h^[j] 1 := base o20
theorem m110 : ∃ i j : ℕ, h^[i] 110 = h^[j] 1 := base o21
theorem m106 : ∃ i j : ℕ, h^[i] 106 = h^[j] 1 := step e106 m110
theorem m107 : ∃ i j : ℕ, h^[i] 107 = h^[j] 1 := step e107 m109
theorem m114 : ∃ i j : ℕ, h^[i] 114 = h^[j] 1 := step e114 m122
theorem m116 : ∃ i j : ℕ, h^[i] 116 = h^[j] 1 := step e116 m122
theorem m117 : ∃ i j : ℕ, h^[i] 117 = h^[j] 1 := step e117 m123
theorem m118 : ∃ i j : ℕ, h^[i] 118 = h^[j] 1 := base o22
theorem m138 : ∃ i j : ℕ, h^[i] 138 = h^[j] 1 := base o25
theorem m130 : ∃ i j : ℕ, h^[i] 130 = h^[j] 1 := step e130 m138
theorem m124 : ∃ i j : ℕ, h^[i] 124 = h^[j] 1 := step e124 m130
theorem m121 : ∃ i j : ℕ, h^[i] 121 = h^[j] 1 := step e121 m124
theorem m125 : ∃ i j : ℕ, h^[i] 125 = h^[j] 1 := step e125 m129
theorem m126 : ∃ i j : ℕ, h^[i] 126 = h^[j] 1 := base o24
theorem m128 : ∃ i j : ℕ, h^[i] 128 = h^[j] 1 := step e128 m136
theorem m131 : ∃ i j : ℕ, h^[i] 131 = h^[j] 1 := step e131 m133
theorem m132 : ∃ i j : ℕ, h^[i] 132 = h^[j] 1 := step e132 m144
theorem m134 : ∃ i j : ℕ, h^[i] 134 = h^[j] 1 := step e134 m138
theorem m147 : ∃ i j : ℕ, h^[i] 147 = h^[j] 1 := step e147 m153
theorem m143 : ∃ i j : ℕ, h^[i] 143 = h^[j] 1 := step e143 m147
theorem m135 : ∃ i j : ℕ, h^[i] 135 = h^[j] 1 := step e135 m143
theorem m172 : ∃ i j : ℕ, h^[i] 172 = h^[j] 1 := base o29
theorem m160 : ∃ i j : ℕ, h^[i] 160 = h^[j] 1 := step e160 m172
theorem m152 : ∃ i j : ℕ, h^[i] 152 = h^[j] 1 := step e152 m160
theorem m140 : ∃ i j : ℕ, h^[i] 140 = h^[j] 1 := step e140 m152
theorem m146 : ∃ i j : ℕ, h^[i] 146 = h^[j] 1 := base o26
theorem m142 : ∃ i j : ℕ, h^[i] 142 = h^[j] 1 := step e142 m146
theorem m162 : ∃ i j : ℕ, h^[i] 162 = h^[j] 1 := base o28
theorem m154 : ∃ i j : ℕ, h^[i] 154 = h^[j] 1 := step e154 m162
theorem m148 : ∃ i j : ℕ, h^[i] 148 = h^[j] 1 := step e148 m154
theorem m150 : ∃ i j : ℕ, h^[i] 150 = h^[j] 1 := base o27
theorem m155 : ∃ i j : ℕ, h^[i] 155 = h^[j] 1 := step e155 m159
theorem m210 : ∃ i j : ℕ, h^[i] 210 = h^[j] 1 := base o34
theorem m206 : ∃ i j : ℕ, h^[i] 206 = h^[j] 1 := step e206 m210
theorem m192 : ∃ i j : ℕ, h^[i] 192 = h^[j] 1 := step e192 m206
theorem m184 : ∃ i j : ℕ, h^[i] 184 = h^[j] 1 := step e184 m192
theorem m168 : ∃ i j : ℕ, h^[i] 168 = h^[j] 1 := step e168 m184
theorem m156 : ∃ i j : ℕ, h^[i] 156 = h^[j] 1 := step e156 m168
theorem m157 : ∃ i j : ℕ, h^[i] 157 = h^[j] 1 := step e157 m159
theorem m158 : ∃ i j : ℕ, h^[i] 158 = h^[j] 1 := step e158 m162
theorem m161 : ∃ i j : ℕ, h^[i] 161 = h^[j] 1 := step e161 m165
theorem m178 : ∃ i j : ℕ, h^[i] 178 = h^[j] 1 := base o30
theorem m170 : ∃ i j : ℕ, h^[i] 170 = h^[j] 1 := step e170 m178
theorem m164 : ∃ i j : ℕ, h^[i] 164 = h^[j] 1 := step e164 m170
theorem m166 : ∃ i j : ℕ, h^[i] 166 = h^[j] 1 := step e166 m170
theorem m169 : ∃ i j : ℕ, h^[i] 169 = h^[j] 1 := step e169 m172
theorem m167 : ∃ i j : ℕ, h^[i] 167 = h^[j] 1 := step e167 m169
theorem m177 : ∃ i j : ℕ, h^[i] 177 = h^[j] 1 := step e177 m181
theorem m171 : ∃ i j : ℕ, h^[i] 171 = h^[j] 1 := step e171 m177
theorem m182 : ∃ i j : ℕ, h^[i] 182 = h^[j] 1 := base o31
theorem m174 : ∃ i j : ℕ, h^[i] 174 = h^[j] 1 := step e174 m182
theorem m198 : ∃ i j : ℕ, h^[i] 198 = h^[j] 1 := base o33
theorem m194 : ∃ i j : ℕ, h^[i] 194 = h^[j] 1 := step e194 m198
theorem m186 : ∃ i j : ℕ, h^[i] 186 = h^[j] 1 := step e186 m194
theorem m176 : ∃ i j : ℕ, h^[i] 176 = h^[j] 1 := step e176 m186
theorem m179 : ∃ i j : ℕ, h^[i] 179 = h^[j] 1 := step e179 m181
theorem m180 : ∃ i j : ℕ, h^[i] 180 = h^[j] 1 := step e180 m198
theorem m209 : ∃ i j : ℕ, h^[i] 209 = h^[j] 1 := step e209 m213
theorem m205 : ∃ i j : ℕ, h^[i] 205 = h^[j] 1 := step e205 m209
theorem m201 : ∃ i j : ℕ, h^[i] 201 = h^[j] 1 := step e201 m205
theorem m199 : ∃ i j : ℕ, h^[i] 199 = h^[j] 1 := step e199 m201
theorem m197 : ∃ i j : ℕ, h^[i] 197 = h^[j] 1 := step e197 m199
theorem m189 : ∃ i j : ℕ, h^[i] 189 = h^[j] 1 := step e189 m197
theorem m185 : ∃ i j : ℕ, h^[i] 185 = h^[j] 1 := step e185 m189
theorem m188 : ∃ i j : ℕ, h^[i] 188 = h^[j] 1 := step e188 m194
theorem m190 : ∃ i j : ℕ, h^[i] 190 = h^[j] 1 := base o32
theorem m196 : ∃ i j : ℕ, h^[i] 196 = h^[j] 1 := step e196 m205
theorem m230 : ∃ i j : ℕ, h^[i] 230 = h^[j] 1 := base o36
theorem m222 : ∃ i j : ℕ, h^[i] 222 = h^[j] 1 := step e222 m230
theorem m218 : ∃ i j : ℕ, h^[i] 218 = h^[j] 1 := step e218 m222
theorem m212 : ∃ i j : ℕ, h^[i] 212 = h^[j] 1 := step e212 m218
theorem m200 : ∃ i j : ℕ, h^[i] 200 = h^[j] 1 := step e200 m212

end OMA.R414H1

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1.H1 := by
  intro n h0 h200
  interval_cases n
  · exact OMA.R414H1.m1
  · exact OMA.R414H1.m2
  · exact OMA.R414H1.m3
  · exact OMA.R414H1.m4
  · exact OMA.R414H1.m5
  · exact OMA.R414H1.m6
  · exact OMA.R414H1.m7
  · exact OMA.R414H1.m8
  · exact OMA.R414H1.m9
  · exact OMA.R414H1.m10
  · exact OMA.R414H1.m11
  · exact OMA.R414H1.m12
  · exact OMA.R414H1.m13
  · exact OMA.R414H1.m14
  · exact OMA.R414H1.m15
  · exact OMA.R414H1.m16
  · exact OMA.R414H1.m17
  · exact OMA.R414H1.m18
  · exact OMA.R414H1.m19
  · exact OMA.R414H1.m20
  · exact OMA.R414H1.m21
  · exact OMA.R414H1.m22
  · exact OMA.R414H1.m23
  · exact OMA.R414H1.m24
  · exact OMA.R414H1.m25
  · exact OMA.R414H1.m26
  · exact OMA.R414H1.m27
  · exact OMA.R414H1.m28
  · exact OMA.R414H1.m29
  · exact OMA.R414H1.m30
  · exact OMA.R414H1.m31
  · exact OMA.R414H1.m32
  · exact OMA.R414H1.m33
  · exact OMA.R414H1.m34
  · exact OMA.R414H1.m35
  · exact OMA.R414H1.m36
  · exact OMA.R414H1.m37
  · exact OMA.R414H1.m38
  · exact OMA.R414H1.m39
  · exact OMA.R414H1.m40
  · exact OMA.R414H1.m41
  · exact OMA.R414H1.m42
  · exact OMA.R414H1.m43
  · exact OMA.R414H1.m44
  · exact OMA.R414H1.m45
  · exact OMA.R414H1.m46
  · exact OMA.R414H1.m47
  · exact OMA.R414H1.m48
  · exact OMA.R414H1.m49
  · exact OMA.R414H1.m50
  · exact OMA.R414H1.m51
  · exact OMA.R414H1.m52
  · exact OMA.R414H1.m53
  · exact OMA.R414H1.m54
  · exact OMA.R414H1.m55
  · exact OMA.R414H1.m56
  · exact OMA.R414H1.m57
  · exact OMA.R414H1.m58
  · exact OMA.R414H1.m59
  · exact OMA.R414H1.m60
  · exact OMA.R414H1.m61
  · exact OMA.R414H1.m62
  · exact OMA.R414H1.m63
  · exact OMA.R414H1.m64
  · exact OMA.R414H1.m65
  · exact OMA.R414H1.m66
  · exact OMA.R414H1.m67
  · exact OMA.R414H1.m68
  · exact OMA.R414H1.m69
  · exact OMA.R414H1.m70
  · exact OMA.R414H1.m71
  · exact OMA.R414H1.m72
  · exact OMA.R414H1.m73
  · exact OMA.R414H1.m74
  · exact OMA.R414H1.m75
  · exact OMA.R414H1.m76
  · exact OMA.R414H1.m77
  · exact OMA.R414H1.m78
  · exact OMA.R414H1.m79
  · exact OMA.R414H1.m80
  · exact OMA.R414H1.m81
  · exact OMA.R414H1.m82
  · exact OMA.R414H1.m83
  · exact OMA.R414H1.m84
  · exact OMA.R414H1.m85
  · exact OMA.R414H1.m86
  · exact OMA.R414H1.m87
  · exact OMA.R414H1.m88
  · exact OMA.R414H1.m89
  · exact OMA.R414H1.m90
  · exact OMA.R414H1.m91
  · exact OMA.R414H1.m92
  · exact OMA.R414H1.m93
  · exact OMA.R414H1.m94
  · exact OMA.R414H1.m95
  · exact OMA.R414H1.m96
  · exact OMA.R414H1.m97
  · exact OMA.R414H1.m98
  · exact OMA.R414H1.m99
  · exact OMA.R414H1.m100
  · exact OMA.R414H1.m101
  · exact OMA.R414H1.m102
  · exact OMA.R414H1.m103
  · exact OMA.R414H1.m104
  · exact OMA.R414H1.m105
  · exact OMA.R414H1.m106
  · exact OMA.R414H1.m107
  · exact OMA.R414H1.m108
  · exact OMA.R414H1.m109
  · exact OMA.R414H1.m110
  · exact OMA.R414H1.m111
  · exact OMA.R414H1.m112
  · exact OMA.R414H1.m113
  · exact OMA.R414H1.m114
  · exact OMA.R414H1.m115
  · exact OMA.R414H1.m116
  · exact OMA.R414H1.m117
  · exact OMA.R414H1.m118
  · exact OMA.R414H1.m119
  · exact OMA.R414H1.m120
  · exact OMA.R414H1.m121
  · exact OMA.R414H1.m122
  · exact OMA.R414H1.m123
  · exact OMA.R414H1.m124
  · exact OMA.R414H1.m125
  · exact OMA.R414H1.m126
  · exact OMA.R414H1.m127
  · exact OMA.R414H1.m128
  · exact OMA.R414H1.m129
  · exact OMA.R414H1.m130
  · exact OMA.R414H1.m131
  · exact OMA.R414H1.m132
  · exact OMA.R414H1.m133
  · exact OMA.R414H1.m134
  · exact OMA.R414H1.m135
  · exact OMA.R414H1.m136
  · exact OMA.R414H1.m137
  · exact OMA.R414H1.m138
  · exact OMA.R414H1.m139
  · exact OMA.R414H1.m140
  · exact OMA.R414H1.m141
  · exact OMA.R414H1.m142
  · exact OMA.R414H1.m143
  · exact OMA.R414H1.m144
  · exact OMA.R414H1.m145
  · exact OMA.R414H1.m146
  · exact OMA.R414H1.m147
  · exact OMA.R414H1.m148
  · exact OMA.R414H1.m149
  · exact OMA.R414H1.m150
  · exact OMA.R414H1.m151
  · exact OMA.R414H1.m152
  · exact OMA.R414H1.m153
  · exact OMA.R414H1.m154
  · exact OMA.R414H1.m155
  · exact OMA.R414H1.m156
  · exact OMA.R414H1.m157
  · exact OMA.R414H1.m158
  · exact OMA.R414H1.m159
  · exact OMA.R414H1.m160
  · exact OMA.R414H1.m161
  · exact OMA.R414H1.m162
  · exact OMA.R414H1.m163
  · exact OMA.R414H1.m164
  · exact OMA.R414H1.m165
  · exact OMA.R414H1.m166
  · exact OMA.R414H1.m167
  · exact OMA.R414H1.m168
  · exact OMA.R414H1.m169
  · exact OMA.R414H1.m170
  · exact OMA.R414H1.m171
  · exact OMA.R414H1.m172
  · exact OMA.R414H1.m173
  · exact OMA.R414H1.m174
  · exact OMA.R414H1.m175
  · exact OMA.R414H1.m176
  · exact OMA.R414H1.m177
  · exact OMA.R414H1.m178
  · exact OMA.R414H1.m179
  · exact OMA.R414H1.m180
  · exact OMA.R414H1.m181
  · exact OMA.R414H1.m182
  · exact OMA.R414H1.m183
  · exact OMA.R414H1.m184
  · exact OMA.R414H1.m185
  · exact OMA.R414H1.m186
  · exact OMA.R414H1.m187
  · exact OMA.R414H1.m188
  · exact OMA.R414H1.m189
  · exact OMA.R414H1.m190
  · exact OMA.R414H1.m191
  · exact OMA.R414H1.m192
  · exact OMA.R414H1.m193
  · exact OMA.R414H1.m194
  · exact OMA.R414H1.m195
  · exact OMA.R414H1.m196
  · exact OMA.R414H1.m197
  · exact OMA.R414H1.m198
  · exact OMA.R414H1.m199
  · exact OMA.R414H1.m200
