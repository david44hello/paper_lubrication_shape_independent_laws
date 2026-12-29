-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import LubricationLaws.Defs
public import LubricationLaws.Proofs.H01Calculus

/-!
# Theorem 1: Unified Hilbert-Sphere Identity, Sharp `1/3` Poiseuille Ceiling, and Cassels Ratio

Proves all three parts of Theorem 1 (`thm:sphere`, Steps 1.1–1.8 of `manuscript.tex`):
1. Exact `h³`-weighted Hilbert-sphere identity for Elrod–Adams `(EA)` (`p_a ≥ p_c`) and
   Hilbert-ball inequality for Reynolds obstacle `(VI)` (exact equality at `p_a = p_c`), plus
   exact positive-pressure truncation equality on `Ω_+ = {p > p_a}`.
2. Universal reduced Poiseuille dominance `D_P(q) ≤ D_P^{inc} ≤ 3 η_0 U² V(h) ≤ (η_0 U² A / h_min) Ψ(r)`,
   saturating at `Ψ(r) = 1/3` for `r ≥ 4`, together with sharpness (1D step attainment and 2D
   wide-rectangle supremum approach, including the vanishing-area patch for `r > 4`).
3. Sharp Cassels dissipation ratio `D_P(q) ≤ D_P^{inc} ≤ 3 ((r-1)/(r+1))² D_C^{full}` (self-contained
   SOS proof in Lean, zero external hypothesis for Cassels/Bhatia–Davis), with 1D attainment at
   `α_C = r² / (r² + 1)`.
-/

@[expose] public section

namespace LubricationLaws

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-! ### Pure algebra -/

private theorem psi_poly {s u : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) (hu : u ≤ 1) (hu' : 1 ≤ u * s ^ 2) :
    u * ((s ^ 3 + 1) - (s ^ 3 + s ^ 2) * u) ^ 2 ≤ (s ^ 2 - 1) ^ 2 := by
  have e : (s ^ 2 - 1) ^ 2 - u * ((s ^ 3 + 1) - (s ^ 3 + s ^ 2) * u) ^ 2 =
      ((1 - u) * (u * s ^ 2 - 1)) * ((s + 1) ^ 2 * (u * s ^ 2 - (s - 1) ^ 2)) := by ring
  have h3 : (s - 1) ^ 2 ≤ 1 := by nlinarith
  have h4 : 0 ≤ (1 - u) * (u * s ^ 2 - 1) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ (s + 1) ^ 2 * (u * s ^ 2 - (s - 1) ^ 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have h6 := mul_nonneg h4 h5
  linarith

private theorem psi_point_lo {s m k : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) (hm : 0 < m)
    (hk : m ≤ k) (hk' : k ≤ s ^ 2 * m) :
    k⁻¹ * (1 - ((s ^ 3 + s ^ 2) / (s ^ 3 + 1) * m) * k⁻¹) ^ 2 ≤
      m⁻¹ * ((s ^ 2 - 1) / (s ^ 3 + 1)) ^ 2 := by
  have k0 : 0 < k := lt_of_lt_of_le hm hk
  have s0 : 0 < s := lt_of_lt_of_le one_pos h1
  have d0 : 0 < s ^ 3 + 1 := by positivity
  have hu : m / k ≤ 1 := (div_le_one k0).2 hk
  have hu' : 1 ≤ m / k * s ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ k0]; linarith
  have key := psi_poly h1 h2 hu hu'
  have e1 : k⁻¹ * (1 - ((s ^ 3 + s ^ 2) / (s ^ 3 + 1) * m) * k⁻¹) ^ 2 =
      (m⁻¹ * ((s ^ 3 + 1)⁻¹) ^ 2) *
        (m / k * ((s ^ 3 + 1) - (s ^ 3 + s ^ 2) * (m / k)) ^ 2) := by
    field_simp
  have e2 : m⁻¹ * ((s ^ 2 - 1) / (s ^ 3 + 1)) ^ 2 =
      (m⁻¹ * ((s ^ 3 + 1)⁻¹) ^ 2) * (s ^ 2 - 1) ^ 2 := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left key (by positivity)

private theorem psi_point_hi {m k : ℝ} (hm : 0 < m) (hk : m ≤ k) :
    k⁻¹ * (1 - (4 / 3 * m) * k⁻¹) ^ 2 ≤ m⁻¹ * (1 / 9) := by
  have k0 : 0 < k := lt_of_lt_of_le hm hk
  have hu : m / k ≤ 1 := (div_le_one k0).2 hk
  have e1 : k⁻¹ * (1 - (4 / 3 * m) * k⁻¹) ^ 2 =
      m⁻¹ * (m / k * (1 - 4 / 3 * (m / k)) ^ 2) := by
    field_simp
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := mul_nonneg (sub_nonneg.2 hu) (sq_nonneg (4 * (m / k) - 1))
  nlinarith [h]

private theorem cassels_point {r m k : ℝ} (hr : 1 ≤ r) (hm : 0 < m) (hk : m ≤ k) (hk' : k ≤ r * m) :
    k⁻¹ * (1 - (2 * r * m / (r + 1)) * k⁻¹) ^ 2 ≤ ((r - 1) / (r + 1)) ^ 2 * k⁻¹ := by
  have k0 : 0 < k := lt_of_lt_of_le hm hk
  have d0 : 0 < r + 1 := by linarith
  rw [mul_comm (((r - 1) / (r + 1)) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e1 : 1 - (2 * r * m / (r + 1)) * k⁻¹ = (k * (r + 1) - 2 * r * m) / (k * (r + 1)) := by
    field_simp
  have e2 : (r - 1) / (r + 1) = (k * (r - 1)) / (k * (r + 1)) := by
    field_simp
  rw [e1, e2, div_pow, div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine sq_le_sq' ?_ ?_ <;> nlinarith

private theorem step_energy_psi {η U m s : ℝ} (hη : 0 < η) (hm : 0 < m) (hs : 0 < s) :
    let α := s ^ 3 / (s ^ 3 + 1)
    let hst := ((1 - α) * m⁻¹ ^ 2 + α * (s ^ 2 * m)⁻¹ ^ 2) /
      ((1 - α) * m⁻¹ ^ 3 + α * (s ^ 2 * m)⁻¹ ^ 3)
    1 / (12 * η) * (α * ((s ^ 2 * m) ^ 3 * (6 * η * U * (s ^ 2 * m - hst) / (s ^ 2 * m) ^ 3) ^ 2)
      + (1 - α) * (m ^ 3 * (6 * η * U * (m - hst) / m ^ 3) ^ 2)) =
      η * U ^ 2 / m * (3 * ((s ^ 2 - 1) / (s ^ 3 + 1)) ^ 2) := by
  intro α hst
  have d0 : 0 < s ^ 3 + 1 := by positivity
  have ha : 1 - α = 1 / (s ^ 3 + 1) := by simp only [α]; field_simp; ring
  have hh : hst = m * (s ^ 2 * (s + 1)) / (s ^ 3 + 1) := by
    simp only [hst]; rw [ha]; simp only [α]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
  rw [hh, ha]; simp only [α]
  field_simp
  ring

private theorem step_energy_cassels {η U m r : ℝ} (hη : 0 < η) (hU : 0 < U) (hm : 0 < m) (hr : 0 < r) :
    let α := r ^ 2 / (r ^ 2 + 1)
    let hst := ((1 - α) * m⁻¹ ^ 2 + α * (r * m)⁻¹ ^ 2) /
      ((1 - α) * m⁻¹ ^ 3 + α * (r * m)⁻¹ ^ 3)
    1 / (12 * η) * (α * ((r * m) ^ 3 * (6 * η * U * (r * m - hst) / (r * m) ^ 3) ^ 2)
      + (1 - α) * (m ^ 3 * (6 * η * U * (m - hst) / m ^ 3) ^ 2)) /
      (η * U ^ 2 * (α * (r * m)⁻¹ + (1 - α) * m⁻¹)) = 3 * ((r - 1) / (r + 1)) ^ 2 := by
  intro α hst
  have d0 : 0 < r ^ 2 + 1 := by positivity
  have ha : 1 - α = 1 / (r ^ 2 + 1) := by simp only [α]; field_simp; ring
  have hh : hst = 2 * m * r / (r + 1) := by
    simp only [hst]; rw [ha]; simp only [α]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    ring
  have hc : α * (r * m)⁻¹ + (1 - α) * m⁻¹ = (r + 1) / (m * (r ^ 2 + 1)) := by
    rw [ha]; simp only [α]; field_simp
  rw [hc, hh, ha]; simp only [α]
  field_simp
  ring

private theorem final_alg {T X Y K1 K2 N B δ E C : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hX : 1 - δ ≤ X) (hY : Y ≤ 1) (hK0 : 0 ≤ K1) (hK : K1 * (1 - δ) ≤ T) (hB : 1 ≤ B)
    (hE : 0 ≤ E) (hN : K2 * N ≤ E / 2 * B) (hd : 4 * δ * T ≤ E / 2)
    (hC : 2 * T * (B * X) - (K1 * (B * Y) + K2 * (N / B)) ≤ C) : B * (T - E) ≤ C := by
  have B0 : 0 < B := lt_of_lt_of_le one_pos hB
  have a1 : K1 ≤ T * (1 + 2 * δ) := by
    have h1 : 0 < 1 - δ := by linarith
    have h2 : T ≤ T * (1 + 2 * δ) * (1 - δ) := by
      nlinarith [mul_nonneg hT (mul_nonneg hδ.le (sub_nonneg.2 hδ'))]
    exact le_of_mul_le_mul_right (hK.trans h2) h1
  have a2 : K1 * (B * Y) ≤ T * (1 + 2 * δ) * B := by
    calc K1 * (B * Y) ≤ K1 * (B * 1) := by gcongr
      _ ≤ T * (1 + 2 * δ) * B := by rw [mul_one]; gcongr
  have a3 : K2 * (N / B) ≤ E / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ B0]; exact hN
  have a4 : E / 2 ≤ B * (E / 2) := by nlinarith
  have a5 : 2 * T * (B * (1 - δ)) ≤ 2 * T * (B * X) := by gcongr
  have a6 : B * (4 * δ * T) ≤ B * (E / 2) := by gcongr
  nlinarith

private theorem K1_alg {κ s m δ I1 I2 : ℝ} (hs : 0 < s) (hm : 0 < m) (hδ : δ < 1)
    (h1 : (1 - δ) * (s ^ 3 / (s ^ 3 + 1)) ≤ I1) (h2 : (1 - δ) * (1 / (s ^ 3 + 1)) ≤ I2) :
    ((s ^ 2 * m) ^ 3 * (κ * (s ^ 2 - 1) / (m ^ 2 * (s ^ 3 + 1) ^ 2)) ^ 2 / I1 +
      m ^ 3 * (κ * (s ^ 2 - 1) / (m ^ 2 * (s ^ 3 + 1) ^ 2)) ^ 2 / I2) * (1 - δ) ≤
      κ ^ 2 * (s ^ 2 - 1) ^ 2 / (m * (s ^ 3 + 1) ^ 2) := by
  have d : 0 < 1 - δ := by linarith
  have d0 : 0 < s ^ 3 + 1 := by positivity
  have p1 : 0 < (1 - δ) * (s ^ 3 / (s ^ 3 + 1)) := by positivity
  have p2 : 0 < (1 - δ) * (1 / (s ^ 3 + 1)) := by positivity
  set L := κ * (s ^ 2 - 1) / (m ^ 2 * (s ^ 3 + 1) ^ 2) with hL
  calc _ ≤ ((s ^ 2 * m) ^ 3 * L ^ 2 / ((1 - δ) * (s ^ 3 / (s ^ 3 + 1))) +
      m ^ 3 * L ^ 2 / ((1 - δ) * (1 / (s ^ 3 + 1)))) * (1 - δ) := by gcongr
    _ = _ := by rw [hL]; field_simp

private theorem J_alg {κ s m : ℝ} (hs : 0 < s) (hm : 0 < m) :
    2 * (κ * (s ^ 2 - 1) / (m ^ 2 * (s ^ 3 + 1) ^ 2) * (s ^ 2 * m - m)) * κ =
      2 * (κ ^ 2 * (s ^ 2 - 1) ^ 2 / (m * (s ^ 3 + 1) ^ 2)) := by
  have d0 : 0 < s ^ 3 + 1 := by positivity
  field_simp

private theorem T_alg {η U m s : ℝ} (hη : 0 < η) (hm : 0 < m) (hs : 0 < s) :
    (6 * η * U) ^ 2 * (s ^ 2 - 1) ^ 2 / (m * (s ^ 3 + 1) ^ 2) =
      12 * η * (η * U ^ 2 / m * (3 * ((s ^ 2 - 1) / (s ^ 3 + 1)) ^ 2)) := by
  have d0 : 0 < s ^ 3 + 1 := by positivity
  field_simp
  ring

private theorem slice_alg {J1 J2 J3 : ℝ} (h : J3 = 0 → J2 = 0) :
    J1 - 2 * (J2 / J3) * J2 + (J2 / J3) ^ 2 * J3 = J1 - J2 ^ 2 / J3 := by
  by_cases h3 : J3 = 0
  · simp [h3, h h3]
  · field_simp; ring

private theorem slice_alg' {J2 J3 c : ℝ} (h3 : 0 ≤ J3) (h : J3 = 0 → J2 = 0) :
    2 * c * J2 - c ^ 2 * J3 ≤ J2 ^ 2 / J3 := by
  by_cases h0 : J3 = 0
  · simp [h0, h h0]
  · have : 0 < J3 := lt_of_le_of_ne h3 (Ne.symm h0)
    rw [le_div_iff₀ this]; nlinarith [sq_nonneg (J2 - c * J3)]

private theorem pw1 {H ρ η e g1 g2 : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (he : 0 < e) :
    (H * ρ / η) * (g1 * (e / (η * ρ) * g1) + g2 * (e / (η * ρ) * g2)) =
      e⁻¹ * (H * ((e / η * g1) ^ 2 + (e / η * g2) ^ 2)) := by
  field_simp

private theorem pw2 {H ρ η e g : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ρ * H * (e / (η * ρ) * g) = H * (e / η * g) := by
  field_simp

private theorem W_alg {k c : ℝ} (hk : 0 < k) :
    (k - c) ^ 2 * k⁻¹ ^ 3 = k⁻¹ - 2 * c * k⁻¹ ^ 2 + c ^ 2 * k⁻¹ ^ 3 := by
  field_simp
  ring

private theorem X_alg {i c : ℝ} :
    i * (1 - c * i) ^ 2 = i - 2 * c * i ^ 2 + c ^ 2 * i ^ 3 := by ring

private theorem amgm {k κ d g g2 : ℝ} (hk : 0 < k) :
    κ * (d * g) ≤ 1 / 2 * (k ^ 3 * (g ^ 2 + g2 ^ 2)) + κ ^ 2 / 2 * (d ^ 2 * k⁻¹ ^ 3) := by
  have h1 : 1 / 2 * (k ^ 3 * (g ^ 2 + g2 ^ 2)) + κ ^ 2 / 2 * (d ^ 2 * k⁻¹ ^ 3) - κ * (d * g) =
      1 / 2 * (k⁻¹ ^ 3 * (k ^ 3 * g - κ * d) ^ 2) + 1 / 2 * (k ^ 3 * g2 ^ 2) := by
    field_simp
    ring
  have h2 : 0 ≤ 1 / 2 * (k⁻¹ ^ 3 * (k ^ 3 * g - κ * d) ^ 2) + 1 / 2 * (k ^ 3 * g2 ^ 2) := by
    positivity
  linarith

private theorem adm_lo {p pc ε Φ : ℝ} (hz : pc ≤ p) (hε : 0 < ε) (hp : Φ ≤ 0) : pc ≤ p + -ε * Φ := by
  have := mul_nonneg hε.le (sub_nonneg.2 hp)
  linarith

private theorem adm_hi {p pa pc e m Φ : ℝ} (hpc : pc ≤ pa) (he : 0 < e) (hm : 0 < m)
    (hp : Φ ≤ e / m * (p - pa)) : pc ≤ p + -(m / e) * Φ := by
  have h1 := mul_le_mul_of_nonneg_left hp (div_pos hm he).le
  have h2 : m / e * (e / m * (p - pa)) = p - pa := by field_simp
  rw [h2] at h1
  linarith

private theorem i2_le {Q k : ℝ} (hk : 0 < k) (hQ : k ≤ Q) : k⁻¹ ^ 2 ≤ Q * k⁻¹ ^ 3 := by
  have h1 : 1 ≤ Q * k⁻¹ := by rw [← div_eq_mul_inv, one_le_div hk]; exact hQ
  have h2 : 0 ≤ k⁻¹ ^ 2 := by positivity
  calc k⁻¹ ^ 2 = 1 * k⁻¹ ^ 2 := by ring
    _ ≤ (Q * k⁻¹) * k⁻¹ ^ 2 := by gcongr
    _ = _ := by ring

private theorem cassels_lt {r : ℝ} (hr : 1 ≤ r) : 3 * ((r - 1) / (r + 1)) ^ 2 < 3 := by
  have d0 : 0 < r + 1 := by linarith
  have h0 : 0 ≤ (r - 1) / (r + 1) := div_nonneg (by linarith) d0.le
  have h1 : (r - 1) / (r + 1) < 1 := by rw [div_lt_one d0]; linarith
  nlinarith

private theorem step_g {β1 β2 L I1 I2 a b x : ℝ}
    (hx : (β2 = 0 ∧ x = a) ∨ (β1 = 0 ∧ x = b)) :
    x * (L * (β1 / I1 - β2 / I2)) = L * a / I1 * β1 - L * b / I2 * β2 := by
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> ring

private theorem step_g2 {β1 β2 L I1 I2 a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p1 : 0 ≤ β1) (p1' : β1 ≤ 1) (p2 : 0 ≤ β2) (p2' : β2 ≤ 1)
    (hx : (β2 = 0 ∧ x = a) ∨ (β1 = 0 ∧ x = b)) :
    x ^ 3 * (L * (β1 / I1 - β2 / I2)) ^ 2 ≤
      a ^ 3 * L ^ 2 / I1 ^ 2 * β1 + b ^ 3 * L ^ 2 / I2 ^ 2 * β2 := by
  have q1 : β1 ^ 2 ≤ β1 := by nlinarith
  have q2 : β2 ^ 2 ≤ β2 := by nlinarith
  have k1 : a ^ 3 * L ^ 2 / I1 ^ 2 * β1 ^ 2 ≤ a ^ 3 * L ^ 2 / I1 ^ 2 * β1 := by gcongr
  have k2 : b ^ 3 * L ^ 2 / I2 ^ 2 * β2 ^ 2 ≤ b ^ 3 * L ^ 2 / I2 ^ 2 * β2 := by gcongr
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    have : a ^ 3 * (L * (β1 / I1 - 0 / I2)) ^ 2 = a ^ 3 * L ^ 2 / I1 ^ 2 * β1 ^ 2 := by ring
    rw [this]; linarith
  · rw [h1, h2]
    have : b ^ 3 * (L * (0 / I1 - β2 / I2)) ^ 2 = b ^ 3 * L ^ 2 / I2 ^ 2 * β2 ^ 2 := by ring
    rw [this]; linarith

private theorem width_alg {E P : ℝ} (hE : 0 < E) (hP : 0 ≤ P) : P ≤ E / 2 * (1 + 2 * P / E) := by
  have h1 : E / 2 * (1 + 2 * P / E) = E / 2 + P := by field_simp
  rw [h1]; linarith

private theorem scale_alg {B N : ℝ} (hB : 0 < B) : B * ((1 / B) ^ 2 * N) = N / B := by
  field_simp

private theorem kap_alg {η U V : ℝ} (hη : 0 < η) :
    1 / (12 * η) * ((6 * η * U) ^ 2 * V) = 3 * η * U ^ 2 * V := by
  field_simp
  ring

private theorem out_alg {η U m P B : ℝ} (hη : 0 < η) (hm : 0 < m) (e : ℝ) :
    1 / (12 * η) * (B * (12 * η * (η * U ^ 2 / m * P) - 12 * η * (η * U ^ 2 / m * e))) =
      η * U ^ 2 * B / m * (P - e) := by
  field_simp

private theorem psi_out_alg {η U m A P : ℝ} (hm : 0 < m) :
    3 * η * U ^ 2 * (A * (m⁻¹ * (P / 3))) = η * U ^ 2 * A / m * P := by
  field_simp

/-! ### Integration helpers -/

private theorem int_congr {β : Type*} [MeasurableSpace β] {μ : Measure β} {F G : β → ℝ}
    (h : ∀ z, F z = G z) : ∫ z, F z ∂μ = ∫ z, G z ∂μ :=
  integral_congr_ae (Eventually.of_forall h)

private theorem int_sub_add {β : Type*} [MeasurableSpace β] {μ : Measure β} {F1 F2 F3 : β → ℝ}
    (i1 : Integrable F1 μ) (i2 : Integrable F2 μ) (i3 : Integrable F3 μ) (c d : ℝ) :
    ∫ z, (F1 z - c * F2 z + d * F3 z) ∂μ =
      (∫ z, F1 z ∂μ) - c * (∫ z, F2 z ∂μ) + d * (∫ z, F3 z ∂μ) := by
  have s2 : Integrable (fun z => c * F2 z) μ := i2.const_mul c
  have s3 : Integrable (fun z => d * F3 z) μ := i3.const_mul d
  have s1 : Integrable (fun z => F1 z - c * F2 z) μ := i1.sub s2
  rw [integral_add s1 s3, integral_sub i1 s2, integral_const_mul, integral_const_mul]

private theorem fin_restrict {Ω : Set E2} (hΩ : PlanarPad Ω) :
    IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩

private theorem h01_congr {Ω : Set E2} {u u' : E2 → ℝ} {g g' : E2 → E2}
    (h : IsInH01 Ω u g) (hu : ∀ᵐ z ∂(volume.restrict Ω), u z = u' z)
    (hg : ∀ᵐ z ∂(volume.restrict Ω), g z = g' z) : IsInH01 Ω u' g' := by
  obtain ⟨h1, h2, h3, ψ, hψ, t1, t2⟩ := h
  refine ⟨(memLp_congr_ae hu).1 h1, (memLp_congr_ae ?_).1 h2, (memLp_congr_ae ?_).1 h3,
    ψ, hψ, ?_, ?_⟩
  · filter_upwards [hg] with z hz
    simp only [hz]
  · filter_upwards [hg] with z hz
    simp only [hz]
  · refine t1.congr fun n => integral_congr_ae ?_
    filter_upwards [hu] with z hz
    simp only [hz]
  · refine t2.congr fun n => integral_congr_ae ?_
    filter_upwards [hg] with z hz
    simp only [hz]

/-! ### Chain rule for primitives of functions that are continuous on `[pc, ∞)` -/

private theorem chain_aux {Ω : Set E2} (hChain : HasSobolevChainRule Ω) {pa pc K : ℝ}
    (hpc : pc ≤ pa) {a : ℝ → ℝ} (ha : ContinuousOn a (Set.Ici pc)) (hK : 0 ≤ K)
    (hb : ∀ s, pc ≤ s → 0 < a s ∧ a s ≤ K) {p : E2 → ℝ} {gp : E2 → E2}
    (hp : IsInH01 Ω (fun z => p z - pa) gp)
    (hge : ∀ᵐ z ∂(volume.restrict Ω), pc ≤ p z) :
    IsInH01 Ω (fun z => ∫ t in pa..p z, a t)
      (fun z => (a (p z) * (gp z).1, a (p z) * (gp z).2)) := by
  have hcm : Continuous (fun x : ℝ => max (pa + x) pc) :=
    (continuous_const.add continuous_id).max continuous_const
  have hB : Continuous (fun x : ℝ => a (max (pa + x) pc)) :=
    ha.comp_continuous hcm (fun x => le_max_right _ _)
  obtain ⟨F, hd, hF⟩ : ∃ F : ℝ → ℝ, (∀ x, HasDerivAt F (a (max (pa + x) pc)) x) ∧
      (∀ u, F u = ∫ t in (0 : ℝ)..u, a (max (pa + t) pc)) :=
    ⟨fun u => ∫ t in (0 : ℝ)..u, a (max (pa + t) pc),
      fun x => (hB.integral_hasStrictDerivAt 0 x).hasDerivAt, fun u => rfl⟩
  have hderiv : deriv F = fun x => a (max (pa + x) pc) := funext fun x => (hd x).deriv
  have hdiff : Differentiable ℝ F := fun x => (hd x).differentiableAt
  have hC1 : ContDiff ℝ 1 F := contDiff_one_iff_deriv.2 ⟨hdiff, by rw [hderiv]; exact hB⟩
  have hL : LipschitzWith ⟨K, hK⟩ F := by
    refine lipschitzWith_of_nnNorm_deriv_le hdiff fun x => ?_
    have h1 := hb (max (pa + x) pc) (le_max_right _ _)
    refine NNReal.coe_le_coe.1 ?_
    show ‖deriv F x‖ ≤ K
    rw [(hd x).deriv, Real.norm_eq_abs, abs_of_pos h1.1]
    exact h1.2
  have h0 : F 0 = 0 := by rw [hF]; exact intervalIntegral.integral_same
  refine h01_congr (hChain _ gp F ⟨K, hK⟩ hp hC1 hL h0) ?_ ?_
  · filter_upwards [hge] with z hz
    show F (p z - pa) = ∫ t in pa..p z, a t
    have e1 : pa + (p z - pa) = p z := by ring
    have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := p z - pa)
      (fun t => a (max t pc)) pa
    rw [add_zero, e1] at h2
    refine (hF _).trans (h2.trans ?_)
    refine intervalIntegral.integral_congr fun t ht => ?_
    have h3 : pc ≤ t := le_trans (le_inf hpc hz) ht.1
    show a (max t pc) = a t
    rw [max_eq_left h3]
  · filter_upwards [hge] with z hz
    show (deriv F (p z - pa) * (gp z).1, deriv F (p z - pa) * (gp z).2) =
      (a (p z) * (gp z).1, a (p z) * (gp z).2)
    have e1 : pa + (p z - pa) = p z := by ring
    rw [(hd _).deriv, e1, max_eq_left hz]

private theorem prim_bounds {pa pc K : ℝ} (hpc : pc ≤ pa) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Ici pc)) (hb : ∀ s, pc ≤ s → 0 < a s ∧ a s ≤ K)
    {s : ℝ} (hs : pc ≤ s) :
    (pa < s → 0 < ∫ t in pa..s, a t) ∧ (s ≤ pa → ∫ t in pa..s, a t ≤ 0) ∧
      (pa ≤ s → ∫ t in pa..s, a t ≤ K * (s - pa)) := by
  have hi : ∀ x y : ℝ, pc ≤ x → pc ≤ y → IntervalIntegrable a volume x y := by
    intro x y hx hy
    refine ContinuousOn.intervalIntegrable (ha.mono fun t ht => ?_)
    show pc ≤ t
    exact le_trans (le_inf hx hy) ht.1
  refine ⟨fun h => intervalIntegral.intervalIntegral_pos_of_pos_on (hi _ _ hpc hs)
    (fun x hx => (hb x (hpc.trans hx.1.le)).1) h, fun h => ?_, fun h => ?_⟩
  · have h1 : 0 ≤ ∫ t in s..pa, a t :=
      intervalIntegral.integral_nonneg h (fun u hu => (hb u (hs.trans hu.1)).1.le)
    have h2 : ∫ t in pa..s, a t = -∫ t in s..pa, a t := intervalIntegral.integral_symm _ _
    linarith
  · have h1 : ∫ t in pa..s, a t ≤ ∫ _t in pa..s, K :=
      intervalIntegral.integral_mono_on h (hi _ _ hpc hs) (continuous_const.intervalIntegrable _ _)
        (fun x hx => (hb x (hpc.trans hx.1)).2)
    have h2 : ∫ _t in pa..s, K = K * (s - pa) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    linarith

private theorem η_pos (L : ConstitutiveLaw) {s : ℝ} (hs : L.p_c ≤ s) : 0 < L.η s :=
  lt_of_lt_of_le L.m_η_pos (L.η_ge s hs)

private theorem qb (L : ConstitutiveLaw) : ∀ s, L.p_c ≤ s →
    0 < L.η0 / L.η s ∧ L.η0 / L.η s ≤ L.η0 / L.m_η := fun s hs =>
  ⟨div_pos L.η0_pos (η_pos L hs),
    div_le_div_of_nonneg_left L.η0_pos.le L.m_η_pos (L.η_ge s hs)⟩

private theorem qc (L : ConstitutiveLaw) :
    ContinuousOn (fun s => L.η0 / L.η s) (Set.Ici L.p_c) :=
  continuousOn_const.div L.η_cont (fun _ hs => (η_pos L hs).ne')

private theorem fb (L : ConstitutiveLaw) : ∀ s, L.p_c ≤ s →
    0 < L.η0 / (L.η s * L.ρ s) ∧ L.η0 / (L.η s * L.ρ s) ≤ L.η0 / L.m_ηρ := fun s hs =>
  ⟨div_pos L.η0_pos (mul_pos (η_pos L hs) (L.ρ_pos s hs)),
    div_le_div_of_nonneg_left L.η0_pos.le L.m_ηρ_pos (L.ηρ_ge s hs)⟩

private theorem fc (L : ConstitutiveLaw) :
    ContinuousOn (fun s => L.η0 / (L.η s * L.ρ s)) (Set.Ici L.p_c) :=
  continuousOn_const.div (L.η_cont.mul L.ρ_cont)
    (fun s hs => (mul_pos (η_pos L hs) (L.ρ_pos s hs)).ne')

/-- Gradient of `Φ(p)`. -/
private noncomputable def gPhi (L : ConstitutiveLaw) (p : E2 → ℝ) (gp : E2 → E2) (z : E2) : E2 :=
  ((L.η0 / (L.η (p z) * L.ρ (p z))) * (gp z).1, (L.η0 / (L.η (p z) * L.ρ (p z))) * (gp z).2)

private theorem q_mem {Ω : Set E2} (hChain : HasSobolevChainRule Ω) (L : ConstitutiveLaw)
    {p : E2 → ℝ} {gp : E2 → E2} (hp : IsInH01 Ω (fun z => p z - L.p_a) gp)
    (hge : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z) :
    IsInH01 Ω (fun z => kirchhoffQ L (p z)) (kirchhoffGrad L p gp) :=
  chain_aux hChain L.pc_le_pa (qc L) (div_pos L.η0_pos L.m_η_pos).le (qb L) hp hge

private theorem phi_mem {Ω : Set E2} (hChain : HasSobolevChainRule Ω) (L : ConstitutiveLaw)
    {p : E2 → ℝ} {gp : E2 → E2} (hp : IsInH01 Ω (fun z => p z - L.p_a) gp)
    (hge : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z) :
    IsInH01 Ω (fun z => enthalpyPhi L (p z)) (gPhi L p gp) :=
  chain_aux hChain L.pc_le_pa (fc L) (div_pos L.η0_pos L.m_ηρ_pos).le (fb L) hp hge

private theorem q_pos_iff (L : ConstitutiveLaw) {s : ℝ} (hs : L.p_c ≤ s) :
    0 < kirchhoffQ L s ↔ L.p_a < s := by
  have h := prim_bounds L.pc_le_pa (qc L) (qb L) hs
  refine ⟨fun h0 => ?_, h.1⟩
  by_contra hc
  exact absurd h0 (not_lt.2 (h.2.1 (not_lt.1 hc)))

private theorem phi_bounds (L : ConstitutiveLaw) {s : ℝ} (hs : L.p_c ≤ s) :
    (L.p_a < s → 0 < enthalpyPhi L s) ∧ (s ≤ L.p_a → enthalpyPhi L s ≤ 0) ∧
      (L.p_a ≤ s → enthalpyPhi L s ≤ L.η0 / L.m_ηρ * (s - L.p_a)) :=
  prim_bounds L.pc_le_pa (fc L) (fb L) hs

private theorem phi_pos_iff (L : ConstitutiveLaw) {s : ℝ} (hs : L.p_c ≤ s) :
    0 < enthalpyPhi L s ↔ L.p_a < s := by
  have h := phi_bounds L hs
  refine ⟨fun h0 => ?_, h.1⟩
  by_contra hc
  exact absurd h0 (not_lt.2 (h.2.1 (not_lt.1 hc)))
/-! ### Weighted quadratic forms -/

private theorem h3_int {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ} (hh : FilmBounds Ω h hMin r)
    {u v : E2 → ℝ} (hu : MemLp u 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω)) :
    Integrable (fun z => (h z) ^ 3 * (u z * v z)) (volume.restrict Ω) := by
  have e : Integrable (fun z => u z * v z) (volume.restrict Ω) := hu.integrable_mul hv
  have m : AEStronglyMeasurable (fun z => (h z) ^ 3) (volume.restrict Ω) :=
    hh.aestronglyMeasurable.pow 3
  have b : ∀ᵐ z ∂(volume.restrict Ω), ‖(h z) ^ 3‖ ≤ (r * hMin) ^ 3 := by
    filter_upwards [hh.ae_bounds] with z hz
    have h0 : 0 ≤ h z := hh.hMin_pos.le.trans hz.1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 3)]
    exact pow_le_pow_left₀ h0 hz.2 3
  exact e.bdd_mul m b

private theorem dot_int {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ} (hh : FilmBounds Ω h hMin r)
    {u v : E2 → ℝ} {a b : E2 → E2} (ha : IsInH01 Ω u a) (hb : IsInH01 Ω v b) :
    Integrable (fun z => (h z) ^ 3 * dot2 (a z) (b z)) (volume.restrict Ω) := by
  have h1 := (h3_int hh ha.2.1 hb.2.1).add (h3_int hh ha.2.2.1 hb.2.2.1)
  refine h1.congr (Eventually.of_forall fun z => ?_)
  show (h z) ^ 3 * ((a z).1 * (b z).1) + (h z) ^ 3 * ((a z).2 * (b z).2) =
    (h z) ^ 3 * ((a z).1 * (b z).1 + (a z).2 * (b z).2)
  ring

private theorem sq_dot (v : E2) : dot2 v v = sqNorm2 v := by
  show v.1 * v.1 + v.2 * v.2 = v.1 ^ 2 + v.2 ^ 2
  ring

private theorem sq_nonneg2 (v : E2) : 0 ≤ sqNorm2 v :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem sq_int {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ} (hh : FilmBounds Ω h hMin r)
    {u : E2 → ℝ} {a : E2 → E2} (ha : IsInH01 Ω u a) :
    Integrable (fun z => (h z) ^ 3 * sqNorm2 (a z)) (volume.restrict Ω) :=
  (dot_int hh ha ha).congr (Eventually.of_forall fun z =>
    congrArg (fun t => (h z) ^ 3 * t) (sq_dot (a z)))

private theorem quad {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ} (hh : FilmBounds Ω h hMin r)
    {u v : E2 → ℝ} {a b : E2 → E2} (ha : IsInH01 Ω u a) (hb : IsInH01 Ω v b) (c : ℝ) :
    ∫ z in Ω, (h z) ^ 3 * sqNorm2 (a z - c • b z) =
      (∫ z in Ω, (h z) ^ 3 * sqNorm2 (a z)) - 2 * c * (∫ z in Ω, (h z) ^ 3 * dot2 (b z) (a z))
        + c ^ 2 * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (b z)) := by
  refine Eq.trans (int_congr fun z => ?_)
    (int_sub_add (sq_int hh ha) (dot_int hh hb ha) (sq_int hh hb) (2 * c) (c ^ 2))
  show (h z) ^ 3 * (((a z).1 - c * (b z).1) ^ 2 + ((a z).2 - c * (b z).2) ^ 2) =
    (h z) ^ 3 * ((a z).1 ^ 2 + (a z).2 ^ 2) -
      2 * c * ((h z) ^ 3 * ((b z).1 * (a z).1 + (b z).2 * (a z).2)) +
      c ^ 2 * ((h z) ^ 3 * ((b z).1 ^ 2 + (b z).2 ^ 2))
  ring

private theorem h3sq_nonneg {Ω : Set E2} {h : E2 → ℝ} {hMin r : ℝ} (hh : FilmBounds Ω h hMin r)
    (g : E2 → E2) : 0 ≤ ∫ z in Ω, (h z) ^ 3 * sqNorm2 (g z) := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hh.ae_bounds] with z hz
  exact mul_nonneg (pow_nonneg (hh.hMin_pos.le.trans hz.1) 3) (sq_nonneg2 _)

private theorem shift_int {Ω : Set E2} (hΩ : PlanarPad Ω) {h : E2 → ℝ} {hMin r : ℝ}
    (hh : FilmBounds Ω h hMin r) {u : E2 → ℝ} {g : E2 → E2} (hu : IsInH01 Ω u g)
    {hs : ℝ → ℝ} {C : ℝ} (hm : Measurable hs) (hC : ∀ y, |hs y| ≤ C) :
    Integrable (fun z => h z * (g z).1) (volume.restrict Ω) ∧
      Integrable (fun z => hs z.2 * (g z).1) (volume.restrict Ω) := by
  have := fin_restrict hΩ
  have g1 : Integrable (fun z => (g z).1) (volume.restrict Ω) := hu.2.1.integrable one_le_two
  have b1 : ∀ᵐ z ∂(volume.restrict Ω), ‖h z‖ ≤ r * hMin := by
    filter_upwards [hh.ae_bounds] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hh.hMin_pos.le.trans hz.1)]
    exact hz.2
  have m2 : AEStronglyMeasurable (fun z : E2 => hs z.2) (volume.restrict Ω) :=
    (hm.comp measurable_snd).aestronglyMeasurable
  have b2 : ∀ᵐ z ∂(volume.restrict Ω), ‖hs z.2‖ ≤ C := Eventually.of_forall fun z => hC z.2
  exact ⟨g1.bdd_mul hh.aestronglyMeasurable b1, g1.bdd_mul m2 b2⟩

private theorem shift {Ω : Set E2} (hΩ : PlanarPad Ω) {h : E2 → ℝ} {hMin r : ℝ}
    (hh : FilmBounds Ω h hMin r) {u : E2 → ℝ} {g : E2 → E2} (hu : IsInH01 Ω u g)
    {hs : ℝ → ℝ} {C : ℝ} (hm : Measurable hs) (hC : ∀ y, |hs y| ≤ C) :
    ∫ z in Ω, (h z - hs z.2) * (g z).1 = ∫ z in Ω, h z * (g z).1 := by
  obtain ⟨i1, i2⟩ := shift_int hΩ hh hu hm hC
  have z0 := integral_slice_mul_partialX_eq_zero hΩ hu hm hC
  have e : ∫ z in Ω, (h z - hs z.2) * (g z).1 =
      ∫ z in Ω, (h z * (g z).1 - hs z.2 * (g z).1) := int_congr fun z => sub_mul _ _ _
  rw [e, integral_sub i1 i2, z0, sub_zero]

/-! ### Testing (EA) and (VI) with `Φ(p)` -/

private theorem lhs_eq {Ω : Set E2} (L : ConstitutiveLaw) (h : E2 → ℝ) {p : E2 → ℝ}
    (gp : E2 → E2) (hge : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z) :
    ∫ z in Ω, ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) * dot2 (gp z) (gPhi L p gp z) =
      L.η0⁻¹ * ∫ z in Ω, (h z) ^ 3 * sqNorm2 (kirchhoffGrad L p gp z) := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hge] with z hz
  exact pw1 (L.ρ_pos _ hz) (η_pos L hz) L.η0_pos

private theorem rhs_eq {Ω : Set E2} (L : ConstitutiveLaw) (h : E2 → ℝ) {p : E2 → ℝ}
    (gp : E2 → E2) (hge : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z) :
    ∫ z in Ω, L.ρ (p z) * h z * (gPhi L p gp z).1 =
      ∫ z in Ω, h z * (kirchhoffGrad L p gp z).1 := by
  refine integral_congr_ae ?_
  filter_upwards [hge] with z hz
  exact pw2 (L.ρ_pos _ hz) (η_pos L hz)

private theorem EA_eq {Ω : Set E2} {L : ConstitutiveLaw} {h : E2 → ℝ} {U : ℝ}
    {p : E2 → ℝ} {gp : E2 → E2} {θ : E2 → ℝ} (hEA : IsWeakEA Ω L h U p gp θ)
    (hChain : HasSobolevChainRule Ω) (hStamp : HasStampacchiaLevelSet Ω) :
    ∫ z in Ω, (h z) ^ 3 * sqNorm2 (kirchhoffGrad L p gp z) =
      6 * L.η0 * U * ∫ z in Ω, h z * (kirchhoffGrad L p gp z).1 := by
  have w := hEA.weak_eq _ _ (phi_mem hChain L hEA.p_h01 hEA.p_ge_pc)
  have rr : ∫ z in Ω, θ z * L.ρ (p z) * h z * (gPhi L p gp z).1 =
      ∫ z in Ω, h z * (kirchhoffGrad L p gp z).1 := by
    refine integral_congr_ae ?_
    filter_upwards [hEA.p_ge_pc, hEA.complementarity,
      hStamp _ gp (L.p_c - L.p_a) hEA.p_h01] with z hz hc hs
    by_cases e : p z = L.p_c
    · have hg : gp z = (0, 0) := hs (by
        show p z - L.p_a = L.p_c - L.p_a
        rw [e])
      have g1 : (gp z).1 = 0 := by rw [hg]
      show θ z * L.ρ (p z) * h z * (L.η0 / (L.η (p z) * L.ρ (p z)) * (gp z).1) =
        h z * (L.η0 / L.η (p z) * (gp z).1)
      rw [g1]; ring
    · have t : θ z = 1 := by
        have h1 := (mul_eq_zero.1 hc).resolve_right (sub_ne_zero.2 e)
        linarith
      show θ z * L.ρ (p z) * h z * (L.η0 / (L.η (p z) * L.ρ (p z)) * (gp z).1) =
        h z * (L.η0 / L.η (p z) * (gp z).1)
      rw [t, one_mul]
      exact pw2 (L.ρ_pos _ hz) (η_pos L hz)
  have w' := (lhs_eq L h gp hEA.p_ge_pc).symm.trans (w.trans (congrArg (fun t => 6 * U * t) rr))
  have w2 := congrArg (fun t => L.η0 * t) w'
  beta_reduce at w2
  rw [mul_inv_cancel_left₀ L.η0_pos.ne'] at w2
  rw [w2]; ring

private theorem VI_test {Ω : Set E2} {L : ConstitutiveLaw} {h : E2 → ℝ} {U : ℝ}
    {p : E2 → ℝ} {gp : E2 → E2} (hVI : IsWeakVI Ω L h U p gp) {φ : E2 → ℝ} {gφ : E2 → E2}
    (hφ : IsInH01 Ω φ gφ) (s : ℝ)
    (hadm : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z + s * φ z) :
    s * (6 * U * ∫ z in Ω, L.ρ (p z) * h z * (gφ z).1) ≤
      s * ∫ z in Ω, ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) * dot2 (gp z) (gφ z) := by
  have hv : IsInH01 Ω (fun z => (p z + s * φ z) - L.p_a)
      (fun z => gp z + (s * (gφ z).1, s * (gφ z).2)) := by
    have h1 := hVI.p_h01.add (hφ.smul s)
    have e : (fun z => (p z + s * φ z) - L.p_a) = fun z => (p z - L.p_a) + s * φ z := by
      funext z; ring
    rw [e]; exact h1
  have w := hVI.weak_vi (fun z => p z + s * φ z) _ hv hadm
  have l : ∫ z in Ω, ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) *
        dot2 (gp z) ((gp z + (s * (gφ z).1, s * (gφ z).2)) - gp z) =
      s * ∫ z in Ω, ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) * dot2 (gp z) (gφ z) := by
    rw [← integral_const_mul]
    refine int_congr fun z => ?_
    show ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) *
        ((gp z).1 * ((gp z).1 + s * (gφ z).1 - (gp z).1) +
          (gp z).2 * ((gp z).2 + s * (gφ z).2 - (gp z).2)) =
      s * (((h z) ^ 3 * L.ρ (p z) / L.η (p z)) *
        ((gp z).1 * (gφ z).1 + (gp z).2 * (gφ z).2))
    ring
  have rr : ∫ z in Ω, L.ρ (p z) * h z *
        ((gp z + (s * (gφ z).1, s * (gφ z).2)).1 - (gp z).1) =
      s * ∫ z in Ω, L.ρ (p z) * h z * (gφ z).1 := by
    rw [← integral_const_mul]
    refine int_congr fun z => ?_
    show L.ρ (p z) * h z * ((gp z).1 + s * (gφ z).1 - (gp z).1) =
      s * (L.ρ (p z) * h z * (gφ z).1)
    ring
  have w' : 6 * U * (s * ∫ z in Ω, L.ρ (p z) * h z * (gφ z).1) ≤
      s * ∫ z in Ω, ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) * dot2 (gp z) (gφ z) := by
    rw [← l, ← rr]; exact w
  linarith

private theorem VI_le {Ω : Set E2} {L : ConstitutiveLaw} {h : E2 → ℝ} {U : ℝ}
    {p : E2 → ℝ} {gp : E2 → E2} (hVI : IsWeakVI Ω L h U p gp)
    (hChain : HasSobolevChainRule Ω) :
    (∫ z in Ω, (h z) ^ 3 * sqNorm2 (kirchhoffGrad L p gp z) ≤
      6 * L.η0 * U * ∫ z in Ω, h z * (kirchhoffGrad L p gp z).1) ∧
    (L.p_a = L.p_c → ∫ z in Ω, (h z) ^ 3 * sqNorm2 (kirchhoffGrad L p gp z) =
      6 * L.η0 * U * ∫ z in Ω, h z * (kirchhoffGrad L p gp z).1) := by
  have hφ := phi_mem hChain L hVI.p_h01 hVI.p_ge_pc
  have hε : 0 < L.m_ηρ / L.η0 := div_pos L.m_ηρ_pos L.η0_pos
  have e0 := L.η0_pos
  have key : ∀ A B : ℝ, L.η0⁻¹ * A ≤ 6 * U * B → A ≤ 6 * L.η0 * U * B := by
    intro A B hAB
    have h1 := mul_le_mul_of_nonneg_left hAB e0.le
    rw [mul_inv_cancel_left₀ e0.ne'] at h1
    linarith
  have key' : ∀ A B : ℝ, 6 * U * B ≤ L.η0⁻¹ * A → 6 * L.η0 * U * B ≤ A := by
    intro A B hAB
    have h1 := mul_le_mul_of_nonneg_left hAB e0.le
    rw [mul_inv_cancel_left₀ e0.ne'] at h1
    linarith
  have hle : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (kirchhoffGrad L p gp z) ≤
      6 * L.η0 * U * ∫ z in Ω, h z * (kirchhoffGrad L p gp z).1 := by
    have t := VI_test hVI hφ (-(L.m_ηρ / L.η0)) (by
      filter_upwards [hVI.p_ge_pc] with z hz
      have b := phi_bounds L hz
      rcases le_total (p z) L.p_a with hc | hc
      · exact adm_lo hz hε (b.2.1 hc)
      · exact adm_hi L.pc_le_pa L.η0_pos L.m_ηρ_pos (b.2.2 hc))
    rw [lhs_eq L h gp hVI.p_ge_pc, rhs_eq L h gp hVI.p_ge_pc] at t
    refine key _ _ (le_of_mul_le_mul_left ?_ hε)
    linarith
  refine ⟨hle, fun hac => le_antisymm hle ?_⟩
  have t := VI_test hVI hφ 1 (by
    filter_upwards [hVI.p_ge_pc] with z hz
    have b := phi_bounds L hz
    have h1 : 0 ≤ enthalpyPhi L (p z) := by
      rcases hz.lt_or_eq with hc | hc
      · exact (b.1 (by rw [hac]; exact hc)).le
      · have h2 : p z = L.p_a := by rw [hac]; exact hc.symm
        rw [h2]
        show 0 ≤ ∫ t in L.p_a..L.p_a, L.η0 / (L.η t * L.ρ t)
        exact intervalIntegral.integral_same.ge
    show L.p_c ≤ p z + 1 * enthalpyPhi L (p z)
    linarith)
  rw [lhs_eq L h gp hVI.p_ge_pc, rhs_eq L h gp hVI.p_ge_pc, one_mul, one_mul] at t
  exact key' _ _ t

/-! ### Truncation -/

private theorem trunc_eq {Ω : Set E2} {L : ConstitutiveLaw} {h : E2 → ℝ} {U : ℝ}
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    (hge : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z)
    (hφ : IsInH01 Ω (posPart (fun z => enthalpyPhi L (p z)))
      (fun z => if 0 < enthalpyPhi L (p z) then gPhi L p gp z else (0, 0))) :
    ∫ z in Ω, ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) *
        dot2 (gp z) (if 0 < enthalpyPhi L (p z) then gPhi L p gp z else (0, 0)) =
      6 * U * ∫ z in Ω, L.ρ (p z) * h z *
        (if 0 < enthalpyPhi L (p z) then gPhi L p gp z else (0, 0) : E2).1 := by
  rcases hSol with ⟨θ, hEA⟩ | hVI
  · refine (hEA.weak_eq _ _ hφ).trans (congrArg (fun t => 6 * U * t) ?_)
    refine integral_congr_ae ?_
    filter_upwards [hge, hEA.complementarity] with z hz hc
    show θ z * L.ρ (p z) * h z *
        (if 0 < enthalpyPhi L (p z) then gPhi L p gp z else (0, 0) : E2).1 =
      L.ρ (p z) * h z * (if 0 < enthalpyPhi L (p z) then gPhi L p gp z else (0, 0) : E2).1
    by_cases h0 : 0 < enthalpyPhi L (p z)
    · have h1 : L.p_a < p z := (phi_pos_iff L hz).1 h0
      have h2 : p z ≠ L.p_c := (lt_of_le_of_lt L.pc_le_pa h1).ne'
      have t : θ z = 1 := by
        have h3 := (mul_eq_zero.1 hc).resolve_right (sub_ne_zero.2 h2)
        linarith
      rw [t, one_mul]
    · rw [ite_eq_right h0]
      show θ z * L.ρ (p z) * h z * (0 : ℝ) = L.ρ (p z) * h z * (0 : ℝ)
      rw [mul_zero, mul_zero]
  · have hε : 0 < L.m_ηρ / L.η0 := div_pos L.m_ηρ_pos L.η0_pos
    have t1 := VI_test hVI hφ 1 (by
      filter_upwards [hge] with z hz
      have h1 : 0 ≤ posPart (fun z => enthalpyPhi L (p z)) z := le_max_right _ _
      show L.p_c ≤ p z + 1 * posPart (fun z => enthalpyPhi L (p z)) z
      linarith)
    have t2 := VI_test hVI hφ (-(L.m_ηρ / L.η0)) (by
      filter_upwards [hge] with z hz
      have b := phi_bounds L hz
      rcases le_total (p z) L.p_a with hc | hc
      · exact adm_lo hz hε (max_le (b.2.1 hc) le_rfl)
      · refine adm_hi L.pc_le_pa L.η0_pos L.m_ηρ_pos (max_le (b.2.2 hc) ?_)
        exact mul_nonneg (div_pos L.η0_pos L.m_ηρ_pos).le (sub_nonneg.2 hc))
    rw [one_mul, one_mul] at t1
    refine le_antisymm (le_of_mul_le_mul_left ?_ hε) t1
    linarith

private theorem trunc_core {Ω : Set E2} {L : ConstitutiveLaw} {h : E2 → ℝ} {U : ℝ}
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    (hge : ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z)
    (hφ : IsInH01 Ω (posPart (fun z => enthalpyPhi L (p z)))
      (fun z => if 0 < enthalpyPhi L (p z) then gPhi L p gp z else (0, 0))) :
    ∫ z in Ω, (h z) ^ 3 *
        sqNorm2 (if 0 < kirchhoffQ L (p z) then kirchhoffGrad L p gp z else (0, 0)) =
      6 * L.η0 * U * ∫ z in Ω, h z *
        (if 0 < kirchhoffQ L (p z) then kirchhoffGrad L p gp z else (0, 0) : E2).1 := by
  have w := trunc_eq hSol hge hφ
  have l : ∫ z in Ω, ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) *
        dot2 (gp z) (if 0 < enthalpyPhi L (p z) then gPhi L p gp z else (0, 0)) =
      L.η0⁻¹ * ∫ z in Ω, (h z) ^ 3 *
        sqNorm2 (if 0 < kirchhoffQ L (p z) then kirchhoffGrad L p gp z else (0, 0)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hge] with z hz
    by_cases h0 : L.p_a < p z
    · rw [ite_eq_left ((phi_pos_iff L hz).2 h0), ite_eq_left ((q_pos_iff L hz).2 h0)]
      exact pw1 (L.ρ_pos _ hz) (η_pos L hz) L.η0_pos
    · rw [ite_eq_right (fun hc => h0 ((phi_pos_iff L hz).1 hc)),
        ite_eq_right (fun hc => h0 ((q_pos_iff L hz).1 hc))]
      show ((h z) ^ 3 * L.ρ (p z) / L.η (p z)) * ((gp z).1 * (0 : ℝ) + (gp z).2 * (0 : ℝ)) =
        L.η0⁻¹ * ((h z) ^ 3 * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2))
      ring
  have rr : ∫ z in Ω, L.ρ (p z) * h z *
        (if 0 < enthalpyPhi L (p z) then gPhi L p gp z else (0, 0) : E2).1 =
      ∫ z in Ω, h z *
        (if 0 < kirchhoffQ L (p z) then kirchhoffGrad L p gp z else (0, 0) : E2).1 := by
    refine integral_congr_ae ?_
    filter_upwards [hge] with z hz
    by_cases h0 : L.p_a < p z
    · rw [ite_eq_left ((phi_pos_iff L hz).2 h0), ite_eq_left ((q_pos_iff L hz).2 h0)]
      exact pw2 (L.ρ_pos _ hz) (η_pos L hz)
    · rw [ite_eq_right (fun hc => h0 ((phi_pos_iff L hz).1 hc)),
        ite_eq_right (fun hc => h0 ((q_pos_iff L hz).1 hc))]
      show L.ρ (p z) * h z * (0 : ℝ) = h z * (0 : ℝ)
      rw [mul_zero, mul_zero]
  rw [l, rr] at w
  have w2 := congrArg (fun t => L.η0 * t) w
  beta_reduce at w2
  rw [mul_inv_cancel_left₀ L.η0_pos.ne'] at w2
  rw [w2]; ring

private theorem sol_base {Ω : Set E2} {L : ConstitutiveLaw} {h : E2 → ℝ} {U : ℝ}
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp) :
    IsInH01 Ω (fun z => p z - L.p_a) gp ∧ ∀ᵐ z ∂(volume.restrict Ω), L.p_c ≤ p z := by
  rcases hSol with ⟨θ, hEA⟩ | hVI
  · exact ⟨hEA.p_h01, hEA.p_ge_pc⟩
  · exact ⟨hVI.p_h01, hVI.p_ge_pc⟩

private theorem energy_le {Ω : Set E2} {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r) {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    (hChain : HasSobolevChainRule Ω) (hStamp : HasStampacchiaLevelSet Ω) :
    poiseuilleEnergy Ω L.η0 h (kirchhoffGrad L p gp) ≤ poiseuilleEnergy Ω L.η0 h gp_inc := by
  obtain ⟨hp, hge⟩ := sol_base hSol
  have hq := q_mem hChain L hp hge
  have A : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (kirchhoffGrad L p gp z) ≤
      6 * L.η0 * U * ∫ z in Ω, h z * (kirchhoffGrad L p gp z).1 := by
    rcases hSol with ⟨θ, hEA⟩ | hVI
    · exact (EA_eq hEA hChain hStamp).le
    · exact (VI_le hVI hChain).1
  have B := A.trans (hLIN.weak_eq _ _ hq).symm.le
  have Q := quad hh hq hLIN.h01 1
  have N := h3sq_nonneg hh (fun z => kirchhoffGrad L p gp z - (1 : ℝ) • gp_inc z)
  have N' := N.trans_eq Q
  have e0 := L.η0_pos
  unfold poiseuilleEnergy
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith
/-! ### Slices -/

private theorem slice_meas {Ω : Set E2} (hm : MeasurableSet Ω) (y : ℝ) :
    MeasurableSet (sliceY Ω y) := by
  show MeasurableSet ((fun x : ℝ => (x, y)) ⁻¹' Ω)
  exact measurable_prodMk_right hm

private theorem slice_ind {Ω : Set E2} (hm : MeasurableSet Ω) (F : E2 → ℝ) (y : ℝ) :
    ∫ x : ℝ, Ω.indicator F (x, y) = ∫ x in sliceY Ω y, F (x, y) := by
  rw [← integral_indicator (slice_meas hm y)]
  refine int_congr fun x => ?_
  by_cases hx : (x, y) ∈ Ω
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ sliceY Ω y from hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ sliceY Ω y from hx)]

private theorem fub {Ω : Set E2} (hm : MeasurableSet Ω) {F : E2 → ℝ}
    (hF : Integrable F (volume.restrict Ω)) :
    Integrable (fun y : ℝ => ∫ x in sliceY Ω y, F (x, y)) ∧
      ∫ z in Ω, F z = ∫ y : ℝ, ∫ x in sliceY Ω y, F (x, y) := by
  have h1 : Integrable (Ω.indicator F) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (integrable_indicator_iff hm).2 hF
  constructor
  · refine h1.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    exact slice_ind hm F y
  · have h2 : ∫ z in Ω, F z = ∫ z, Ω.indicator F z := (integral_indicator hm).symm
    exact h2.trans ((integral_prod_symm _ h1).trans (int_congr fun y => slice_ind hm F y))

private theorem ae_slice {Ω : Set E2} (hm : MeasurableSet Ω) {P : E2 → Prop}
    (h : ∀ᵐ z ∂(volume.restrict Ω), P z) :
    ∀ᵐ y : ℝ, ∀ᵐ x ∂(volume.restrict (sliceY Ω y)), P (x, y) := by
  have h1 : ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), z ∈ Ω → P z :=
    (ae_restrict_iff' hm).1 h
  have h2 : ∀ᵐ w ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
      Prod.swap w ∈ Ω → P (Prod.swap w) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  filter_upwards [h3] with y hy
  exact (ae_restrict_iff' (slice_meas hm y)).2 hy

private theorem bdd_int {β : Type*} [MeasurableSpace β] {μ : Measure β} (hμ : μ Set.univ < ⊤)
    {F : β → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ z, |F z| ≤ C) : Integrable F μ := by
  have : IsFiniteMeasure μ := ⟨hμ⟩
  exact Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hC)

/-- Facts on the slice variance for an everywhere bounded measurable film. -/
private theorem var_meas {Ω : Set E2} (hΩ : PlanarPad Ω) {k : E2 → ℝ} (hk : Measurable k)
    {m Q : ℝ} (hm0 : 0 < m) (hb : ∀ z, m ≤ k z ∧ k z ≤ Q) :
    ∃ hs : ℝ → ℝ, Measurable hs ∧ (∀ y, |hs y| ≤ Q) ∧
      Integrable (fun z => (k z - hs z.2) ^ 2 * (k z)⁻¹ ^ 3) (volume.restrict Ω) ∧
      ∫ z in Ω, (k z - hs z.2) ^ 2 * (k z)⁻¹ ^ 3 = sliceVariance Ω k ∧
      ∀ c : ℝ, Integrable (fun z => (k z)⁻¹ * (1 - c * (k z)⁻¹) ^ 2) (volume.restrict Ω) ∧
        sliceVariance Ω k ≤ ∫ z in Ω, (k z)⁻¹ * (1 - c * (k z)⁻¹) ^ 2 := by
  have hm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hQ : 0 ≤ Q := (hm0.le.trans (hb (0, 0)).1).trans (hb (0, 0)).2
  have k0 : ∀ z, 0 < k z := fun z => lt_of_lt_of_le hm0 (hb z).1
  have i0 : ∀ z, 0 < (k z)⁻¹ := fun z => inv_pos.2 (k0 z)
  have i1 : ∀ z, (k z)⁻¹ ≤ m⁻¹ := fun z => inv_anti₀ hm0 (hb z).1
  have hi : Measurable (fun z => (k z)⁻¹) := hk.inv
  have hμ : (volume.restrict Ω) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top
  have hfin : ∀ y, volume (sliceY Ω y) < ⊤ := by
    intro y
    have h1 : Bornology.IsBounded (sliceY Ω y) :=
      hΩ.isBounded.image_fst.subset (fun x hx => ⟨(x, y), hx, rfl⟩)
    exact h1.measure_lt_top
  have hμs : ∀ y, (volume.restrict (sliceY Ω y)) Set.univ < ⊤ := by
    intro y; rw [Measure.restrict_apply_univ]; exact hfin y
  have habs : ∀ n : ℕ, ∀ z, |(k z)⁻¹ ^ n| ≤ m⁻¹ ^ n := by
    intro n z
    rw [abs_of_nonneg (pow_nonneg (i0 z).le n)]
    exact pow_le_pow_left₀ (i0 z).le (i1 z) n
  have IO : ∀ n : ℕ, Integrable (fun z => (k z)⁻¹ ^ n) (volume.restrict Ω) :=
    fun n => bdd_int hμ (hi.pow_const n) (habs n)
  have IS : ∀ (n : ℕ) (y : ℝ),
      Integrable (fun x : ℝ => (k (x, y))⁻¹ ^ n) (volume.restrict (sliceY Ω y)) :=
    fun n y => bdd_int (hμs y) ((hi.pow_const n).comp measurable_prodMk_right)
      (fun x => habs n (x, y))
  have IO1 : Integrable (fun z => (k z)⁻¹) (volume.restrict Ω) :=
    (IO 1).congr (Eventually.of_forall fun z => pow_one _)
  have IS1 : ∀ y : ℝ, Integrable (fun x : ℝ => (k (x, y))⁻¹) (volume.restrict (sliceY Ω y)) :=
    fun y => (IS 1 y).congr (Eventually.of_forall fun x => pow_one _)
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℝ → ℝ, ∀ n y, J n y = ∫ x in sliceY Ω y, (k (x, y))⁻¹ ^ n :=
    ⟨fun n y => ∫ x in sliceY Ω y, (k (x, y))⁻¹ ^ n, fun n y => rfl⟩
  obtain ⟨J1, hJ1⟩ : ∃ J1 : ℝ → ℝ, ∀ y, J1 y = ∫ x in sliceY Ω y, (k (x, y))⁻¹ :=
    ⟨fun y => ∫ x in sliceY Ω y, (k (x, y))⁻¹, fun y => rfl⟩
  have hJm : ∀ n, Measurable (J n) := by
    intro n
    have h1 : StronglyMeasurable (Ω.indicator (fun z => (k z)⁻¹ ^ n)) :=
      ((hi.pow_const n).indicator hm).stronglyMeasurable
    have h2 : StronglyMeasurable
        (fun y : ℝ => ∫ x : ℝ, Ω.indicator (fun z => (k z)⁻¹ ^ n) (x, y)) :=
      h1.integral_prod_left'
    have h3 : J n = fun y : ℝ => ∫ x : ℝ, Ω.indicator (fun z => (k z)⁻¹ ^ n) (x, y) :=
      funext fun y => (hJ n y).trans (slice_ind hm (fun z => (k z)⁻¹ ^ n) y).symm
    rw [h3]; exact h2.measurable
  have hJ0 : ∀ n y, 0 ≤ J n y := by
    intro n y
    rw [hJ]
    exact integral_nonneg fun x => pow_nonneg (i0 _).le n
  have hJ23 : ∀ y, J 2 y ≤ Q * J 3 y := by
    intro y
    rw [hJ, hJ, ← integral_const_mul]
    exact integral_mono (IS 2 y) ((IS 3 y).const_mul Q) fun x => i2_le (k0 _) (hb _).2
  have hJz : ∀ y, J 3 y = 0 → J 2 y = 0 := by
    intro y h3
    have h1 := hJ23 y
    rw [h3, mul_zero] at h1
    exact le_antisymm h1 (hJ0 2 y)
  -- the optimal shift
  obtain ⟨hs, hsd⟩ : ∃ hs : ℝ → ℝ, ∀ y, hs y = J 2 y / J 3 y := ⟨fun y => J 2 y / J 3 y, fun y => rfl⟩
  have hsm : Measurable hs := by
    have : hs = fun y => J 2 y / J 3 y := funext hsd
    rw [this]; exact (hJm 2).div (hJm 3)
  have hs0 : ∀ y, 0 ≤ hs y := fun y => by rw [hsd]; exact div_nonneg (hJ0 2 y) (hJ0 3 y)
  have hsQ : ∀ y, hs y ≤ Q := fun y => by
    rw [hsd]; exact div_le_of_le_mul₀ (hJ0 3 y) hQ (hJ23 y)
  have hsabs : ∀ y, |hs y| ≤ Q := fun y => by rw [abs_of_nonneg (hs0 y)]; exact hsQ y
  have IW : Integrable (fun z => (k z - hs z.2) ^ 2 * (k z)⁻¹ ^ 3) (volume.restrict Ω) := by
    refine bdd_int (C := Q ^ 2 * m⁻¹ ^ 3) hμ
      (((hk.sub (hsm.comp measurable_snd)).pow_const 2).mul (hi.pow_const 3)) fun z => ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (k z - hs z.2))]
    have a1 : (k z - hs z.2) ^ 2 ≤ Q ^ 2 :=
      sq_le_sq' (by linarith [k0 z, hsQ z.2]) (by linarith [(hb z).2, hs0 z.2])
    exact mul_le_mul a1 (habs 3 z) (abs_nonneg _) (sq_nonneg _)
  -- slice integrals of quadratic expressions
  have hq : ∀ y c : ℝ, ∫ x in sliceY Ω y,
      ((k (x, y))⁻¹ - 2 * c * (k (x, y))⁻¹ ^ 2 + c ^ 2 * (k (x, y))⁻¹ ^ 3) =
      J1 y - 2 * c * J 2 y + c ^ 2 * J 3 y := by
    intro y c
    rw [hJ1, hJ, hJ]
    exact int_sub_add (IS1 y) (IS 2 y) (IS 3 y) (2 * c) (c ^ 2)
  have hWs : ∀ y, ∫ x in sliceY Ω y, (k (x, y) - hs y) ^ 2 * (k (x, y))⁻¹ ^ 3 =
      J1 y - J 2 y ^ 2 / J 3 y := by
    intro y
    refine (int_congr fun x => W_alg (k0 (x, y))).trans ((hq y (hs y)).trans ?_)
    rw [hsd]
    exact slice_alg (hJz y)
  obtain ⟨fW1, fW2⟩ := fub hm IW
  obtain ⟨fI1, fI2⟩ := fub hm IO1
  have FW : Integrable (fun y => J1 y - J 2 y ^ 2 / J 3 y) volume :=
    fW1.congr (Eventually.of_forall hWs)
  have FI : Integrable J1 volume := fI1.congr (Eventually.of_forall fun y => (hJ1 y).symm)
  have eW : ∫ z in Ω, (k z - hs z.2) ^ 2 * (k z)⁻¹ ^ 3 = ∫ y, (J1 y - J 2 y ^ 2 / J 3 y) :=
    fW2.trans (int_congr hWs)
  have eI : ∫ z in Ω, (k z)⁻¹ = ∫ y, J1 y := fI2.trans (int_congr fun y => (hJ1 y).symm)
  have eD : ∫ y, J 2 y ^ 2 / J 3 y = (∫ y, J1 y) - ∫ y, (J1 y - J 2 y ^ 2 / J 3 y) := by
    rw [← integral_sub FI FW]
    exact int_congr fun y => by ring
  have eV : sliceVariance Ω k = (∫ z in Ω, (k z)⁻¹) - ∫ y, J 2 y ^ 2 / J 3 y := by
    unfold sliceVariance
    congr 1
    refine int_congr fun y => ?_
    rw [← hJ 2 y, ← hJ 3 y]
    by_cases hv : 0 < volume.real (sliceY Ω y)
    · rw [ite_eq_left hv]
    · rw [ite_eq_right hv]
      have h0 : volume.real (sliceY Ω y) = 0 := le_antisymm (not_lt.1 hv) ENNReal.toReal_nonneg
      have hz : volume (sliceY Ω y) = 0 :=
        ((ENNReal.toReal_eq_zero_iff _).1 h0).resolve_right (hfin y).ne
      have h2 : J 2 y = 0 := by
        rw [hJ, Measure.restrict_eq_zero.2 hz, integral_zero_measure]
      rw [h2]; ring
  have eVW : ∫ z in Ω, (k z - hs z.2) ^ 2 * (k z)⁻¹ ^ 3 = sliceVariance Ω k := by
    rw [eV, eD, eI, eW]; ring
  refine ⟨hs, hsm, hsabs, IW, eVW, fun c => ?_⟩
  have IX : Integrable (fun z => (k z)⁻¹ * (1 - c * (k z)⁻¹) ^ 2) (volume.restrict Ω) := by
    refine ((IO1.sub ((IO 2).const_mul (2 * c))).add ((IO 3).const_mul (c ^ 2))).congr
      (Eventually.of_forall fun z => ?_)
    exact X_alg.symm
  refine ⟨IX, ?_⟩
  obtain ⟨fX1, fX2⟩ := fub hm IX
  have hXs : ∀ y, ∫ x in sliceY Ω y, (k (x, y))⁻¹ * (1 - c * (k (x, y))⁻¹) ^ 2 =
      J1 y - 2 * c * J 2 y + c ^ 2 * J 3 y :=
    fun y => (int_congr fun x => X_alg).trans (hq y c)
  have FX : Integrable (fun y => J1 y - 2 * c * J 2 y + c ^ 2 * J 3 y) volume :=
    fX1.congr (Eventually.of_forall hXs)
  have eX : ∫ z in Ω, (k z)⁻¹ * (1 - c * (k z)⁻¹) ^ 2 =
      ∫ y, (J1 y - 2 * c * J 2 y + c ^ 2 * J 3 y) := fX2.trans (int_congr hXs)
  rw [← eVW, eW, eX]
  refine integral_mono FW FX fun y => ?_
  have h1 := slice_alg' (c := c) (hJ0 3 y) (hJz y)
  show J1 y - J 2 y ^ 2 / J 3 y ≤ J1 y - 2 * c * J 2 y + c ^ 2 * J 3 y
  linarith

private theorem var_facts {Ω : Set E2} (hΩ : PlanarPad Ω) {h : E2 → ℝ} {hMin r : ℝ}
    (hh : FilmBounds Ω h hMin r) :
    ∃ hs : ℝ → ℝ, Measurable hs ∧ (∀ y, |hs y| ≤ r * hMin) ∧
      Integrable (fun z => (h z - hs z.2) ^ 2 * (h z)⁻¹ ^ 3) (volume.restrict Ω) ∧
      ∫ z in Ω, (h z - hs z.2) ^ 2 * (h z)⁻¹ ^ 3 = sliceVariance Ω h ∧
      ∀ c : ℝ, Integrable (fun z => (h z)⁻¹ * (1 - c * (h z)⁻¹) ^ 2) (volume.restrict Ω) ∧
        sliceVariance Ω h ≤ ∫ z in Ω, (h z)⁻¹ * (1 - c * (h z)⁻¹) ^ 2 := by
  have hm : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hmr : hMin ≤ r * hMin := le_mul_of_one_le_left hh.hMin_pos.le hh.r_ge_one
  obtain ⟨k, hk, hb, hkh⟩ : ∃ k : E2 → ℝ, Measurable k ∧
      (∀ z, hMin ≤ k z ∧ k z ≤ r * hMin) ∧ ∀ᵐ z ∂(volume.restrict Ω), h z = k z := by
    refine ⟨fun z => max hMin (min (hh.aestronglyMeasurable.mk h z) (r * hMin)),
      measurable_const.max (hh.aestronglyMeasurable.measurable_mk.min measurable_const),
      fun z => ⟨le_max_left _ _, max_le hmr (min_le_right _ _)⟩, ?_⟩
    filter_upwards [hh.aestronglyMeasurable.ae_eq_mk, hh.ae_bounds] with z hz hbz
    show h z = max hMin (min (hh.aestronglyMeasurable.mk h z) (r * hMin))
    rw [← hz, min_eq_left hbz.2, max_eq_right hbz.1]
  have eV : sliceVariance Ω h = sliceVariance Ω k := by
    unfold sliceVariance
    have e1 : ∫ z in Ω, (h z)⁻¹ = ∫ z in Ω, (k z)⁻¹ := by
      refine integral_congr_ae ?_
      filter_upwards [hkh] with z hz
      simp only [hz]
    rw [e1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_slice hm hkh] with y hy
    have e2 : ∫ x in sliceY Ω y, (h (x, y))⁻¹ ^ 2 = ∫ x in sliceY Ω y, (k (x, y))⁻¹ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hy] with x hx
      simp only [hx]
    have e3 : ∫ x in sliceY Ω y, (h (x, y))⁻¹ ^ 3 = ∫ x in sliceY Ω y, (k (x, y))⁻¹ ^ 3 := by
      refine integral_congr_ae ?_
      filter_upwards [hy] with x hx
      simp only [hx]
    simp only [e2, e3]
  obtain ⟨hs, h1, h2, h3, h4, h5⟩ := var_meas hΩ hk hh.hMin_pos hb
  have eW : ∀ᵐ z ∂(volume.restrict Ω), (k z - hs z.2) ^ 2 * (k z)⁻¹ ^ 3 =
      (h z - hs z.2) ^ 2 * (h z)⁻¹ ^ 3 := by
    filter_upwards [hkh] with z hz
    rw [hz]
  refine ⟨hs, h1, h2, h3.congr eW, ?_, fun c => ?_⟩
  · rw [eV, ← h4]; exact (integral_congr_ae eW).symm
  · have eX : ∀ᵐ z ∂(volume.restrict Ω), (k z)⁻¹ * (1 - c * (k z)⁻¹) ^ 2 =
        (h z)⁻¹ * (1 - c * (h z)⁻¹) ^ 2 := by
      filter_upwards [hkh] with z hz
      rw [hz]
    refine ⟨(h5 c).1.congr eX, ?_⟩
    rw [eV]; exact (h5 c).2.trans_eq (integral_congr_ae eX)

private theorem inc_le_var {Ω : Set E2} (hΩ : PlanarPad Ω) {h : E2 → ℝ} {η0 hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r) {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω η0 h U p_inc gp_inc) :
    poiseuilleEnergy Ω η0 h gp_inc ≤ 3 * η0 * U ^ 2 * sliceVariance Ω h := by
  obtain ⟨hs, h1, h2, h3, h4, -⟩ := var_facts hΩ hh
  have e0 := hLIN.η0_pos
  have w := hLIN.weak_eq _ _ hLIN.h01
  have w1 : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z) =
      6 * η0 * U * ∫ z in Ω, (h z - hs z.2) * (gp_inc z).1 := by
    rw [shift hΩ hh hLIN.h01 h1 h2, ← w]
    exact int_congr fun z => congrArg (fun t => (h z) ^ 3 * t) (sq_dot _).symm
  obtain ⟨i1, i2⟩ := shift_int hΩ hh hLIN.h01 h1 h2
  have i3 : Integrable (fun z => (h z - hs z.2) * (gp_inc z).1) (volume.restrict Ω) :=
    (i1.sub i2).congr (Eventually.of_forall fun z => (sub_mul _ _ _).symm)
  have i4 : Integrable (fun z => 6 * η0 * U * ((h z - hs z.2) * (gp_inc z).1))
      (volume.restrict Ω) := i3.const_mul _
  have i5 : Integrable (fun z => 1 / 2 * ((h z) ^ 3 * sqNorm2 (gp_inc z)))
      (volume.restrict Ω) := (sq_int hh hLIN.h01).const_mul _
  have i6 : Integrable (fun z => (6 * η0 * U) ^ 2 / 2 * ((h z - hs z.2) ^ 2 * (h z)⁻¹ ^ 3))
      (volume.restrict Ω) := h3.const_mul _
  have M : ∫ z in Ω, 6 * η0 * U * ((h z - hs z.2) * (gp_inc z).1) ≤
      ∫ z in Ω, (1 / 2 * ((h z) ^ 3 * sqNorm2 (gp_inc z)) +
        (6 * η0 * U) ^ 2 / 2 * ((h z - hs z.2) ^ 2 * (h z)⁻¹ ^ 3)) := by
    refine integral_mono_ae i4 (i5.add i6) ?_
    filter_upwards [hh.ae_bounds] with z hz
    exact amgm (lt_of_lt_of_le hh.hMin_pos hz.1)
  rw [integral_const_mul, integral_add i5 i6, integral_const_mul, integral_const_mul, h4,
    ← w1] at M
  have M2 : ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z) ≤
      (6 * η0 * U) ^ 2 * sliceVariance Ω h := by linarith
  unfold poiseuilleEnergy
  calc 1 / (12 * η0) * ∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z)
      ≤ 1 / (12 * η0) * ((6 * η0 * U) ^ 2 * sliceVariance Ω h) :=
        mul_le_mul_of_nonneg_left M2 (by positivity)
    _ = 3 * η0 * U ^ 2 * sliceVariance Ω h := kap_alg e0

/-! ### The ceiling function -/

private theorem rp {s : ℝ} (hs : 0 < s) : (s ^ 2) ^ ((3 : ℝ) / 2) = s ^ 3 := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s 3]
  congr 1
  norm_num

private theorem psi_lo {s : ℝ} (hs : 0 < s) (h4 : s ^ 2 ≤ 4) :
    psiBound (s ^ 2) = 3 * ((s ^ 2 - 1) / (s ^ 3 + 1)) ^ 2 := by
  unfold psiBound
  rw [ite_eq_left h4, rp hs]

private theorem exists_sqrt {r : ℝ} (hr : 1 ≤ r) : ∃ s : ℝ, 1 ≤ s ∧ r = s ^ 2 :=
  ⟨Real.sqrt r, Real.one_le_sqrt.2 hr, (Real.sq_sqrt (by linarith)).symm⟩

private theorem psi_const {r m : ℝ} (hr : 1 ≤ r) (hm : 0 < m) :
    ∃ c : ℝ, ∀ k, m ≤ k → k ≤ r * m →
      k⁻¹ * (1 - c * k⁻¹) ^ 2 ≤ m⁻¹ * (psiBound r / 3) := by
  by_cases h4 : r ≤ 4
  · obtain ⟨s, hs, rfl⟩ := exists_sqrt hr
    have h2 : s ≤ 2 := by nlinarith
    refine ⟨(s ^ 3 + s ^ 2) / (s ^ 3 + 1) * m, fun k h1 h3 => ?_⟩
    have e : psiBound (s ^ 2) / 3 = ((s ^ 2 - 1) / (s ^ 3 + 1)) ^ 2 := by
      rw [psi_lo (by linarith) h4]; ring
    rw [e]
    exact psi_point_lo hs h2 hm h1 h3
  · refine ⟨4 / 3 * m, fun k h1 _ => ?_⟩
    have e : psiBound r / 3 = 1 / 9 := by
      unfold psiBound; rw [ite_eq_right h4]; norm_num
    rw [e]
    exact psi_point_hi hm h1

private theorem var_le_psi {Ω : Set E2} (hΩ : PlanarPad Ω) {h : E2 → ℝ} {hMin r : ℝ}
    (hh : FilmBounds Ω h hMin r) :
    sliceVariance Ω h ≤ area2 Ω * (hMin⁻¹ * (psiBound r / 3)) := by
  obtain ⟨hs, -, -, -, -, h5⟩ := var_facts hΩ hh
  obtain ⟨c, hc⟩ := psi_const hh.r_ge_one hh.hMin_pos
  have := fin_restrict hΩ
  have h1 : ∫ z in Ω, (h z)⁻¹ * (1 - c * (h z)⁻¹) ^ 2 ≤
      ∫ _z in Ω, hMin⁻¹ * (psiBound r / 3) := by
    refine integral_mono_ae (h5 c).1 (integrable_const _) ?_
    filter_upwards [hh.ae_bounds] with z hz
    exact hc _ hz.1 hz.2
  rw [setIntegral_const, smul_eq_mul] at h1
  exact (h5 c).2.trans h1

private theorem var_le_cassels {Ω : Set E2} (hΩ : PlanarPad Ω) {h : E2 → ℝ} {hMin r : ℝ}
    (hh : FilmBounds Ω h hMin r) :
    sliceVariance Ω h ≤ ((r - 1) / (r + 1)) ^ 2 * ∫ z in Ω, (h z)⁻¹ := by
  obtain ⟨hs, -, -, -, -, h5⟩ := var_facts hΩ hh
  have i0 : Integrable (fun z => (h z)⁻¹) (volume.restrict Ω) :=
    (h5 0).1.congr (Eventually.of_forall fun z => by
      show (h z)⁻¹ * (1 - 0 * (h z)⁻¹) ^ 2 = (h z)⁻¹
      ring)
  refine (h5 (2 * r * hMin / (r + 1))).2.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (h5 _).1 (i0.const_mul _) ?_
  filter_upwards [hh.ae_bounds] with z hz
  exact cassels_point hh.r_ge_one hh.hMin_pos hz.1 hz.2

/-! ### One-dimensional step integrals -/

private theorem step_int {α A B : ℝ} (h0 : 0 < α) (h1 : α < 1) {f : ℝ → ℝ}
    (hA : ∀ x, x < α → f x = A) (hB : ∀ x, α ≤ x → f x = B) :
    ∫ x in Set.Ioo (0 : ℝ) 1, f x = α * A + (1 - α) * B := by
  have c1 : Set.EqOn f (fun _ => A) (Set.Ioo 0 α) := fun x hx => hA x hx.2
  have c2 : Set.EqOn f (fun _ => B) (Set.Ico α 1) := fun x hx => hB x hx.1
  have n1 : volume (Set.Ioo 0 α) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have n2 : volume (Set.Ico α 1) ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have i1 : IntegrableOn f (Set.Ioo 0 α) volume :=
    (integrableOn_const (C := A) n1).congr_fun c1.symm measurableSet_Ioo
  have i2 : IntegrableOn f (Set.Ico α 1) volume :=
    (integrableOn_const (C := B) n2).congr_fun c2.symm measurableSet_Ico
  have e1 : ∫ x in Set.Ioo 0 α, f x = α * A := by
    rw [setIntegral_congr_fun measurableSet_Ioo c1, setIntegral_const,
      Real.volume_real_Ioo_of_le h0.le, smul_eq_mul, sub_zero]
  have e2 : ∫ x in Set.Ico α 1, f x = (1 - α) * B := by
    rw [setIntegral_congr_fun measurableSet_Ico c2, setIntegral_const,
      Real.volume_real_Ico_of_le h1.le, smul_eq_mul]
  have hd : Disjoint (Set.Ioo 0 α) (Set.Ico α 1) :=
    Set.disjoint_left.2 fun x hx hy => absurd hx.2 (not_lt.2 hy.1)
  rw [← Set.Ioo_union_Ico_eq_Ioo h0 h1.le, setIntegral_union hd measurableSet_Ico i1 i2, e1, e2]

private theorem step_vals (m r α : ℝ) :
    (∀ x, x < α → twoLevelStepH 1 m r (1 - α) x = r * m) ∧
      (∀ x, α ≤ x → twoLevelStepH 1 m r (1 - α) x = m) := by
  constructor
  · intro x hx
    unfold twoLevelStepH
    rw [ite_eq_left (by linarith)]
  · intro x hx
    unfold twoLevelStepH
    rw [ite_eq_right (by linarith)]

private theorem step_poiseuille {η0 U m r α : ℝ} (h0 : 0 < α) (h1 : α < 1) (H : ℝ) :
    poiseuilleEnergy1D 1 η0 (twoLevelStepH 1 m r (1 - α))
      (fun x => 6 * η0 * U * (twoLevelStepH 1 m r (1 - α) x - H) /
        (twoLevelStepH 1 m r (1 - α) x) ^ 3) =
    1 / (12 * η0) * (α * ((r * m) ^ 3 * (6 * η0 * U * (r * m - H) / (r * m) ^ 3) ^ 2)
      + (1 - α) * (m ^ 3 * (6 * η0 * U * (m - H) / m ^ 3) ^ 2)) := by
  obtain ⟨v1, v2⟩ := step_vals m r α
  unfold poiseuilleEnergy1D
  refine congrArg (fun t => 1 / (12 * η0) * t) (step_int h0 h1 (fun x hx => ?_) (fun x hx => ?_))
  · simp only [v1 x hx]
  · simp only [v2 x hx]

private theorem step_couette {η0 U m r α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    couetteFull1D 1 η0 (twoLevelStepH 1 m r (1 - α)) U =
      η0 * U ^ 2 * (α * (r * m)⁻¹ + (1 - α) * m⁻¹) := by
  obtain ⟨v1, v2⟩ := step_vals m r α
  unfold couetteFull1D
  refine congrArg (fun t => η0 * U ^ 2 * t) (step_int h0 h1 (fun x hx => ?_) (fun x hx => ?_))
  · rw [v1 x hx]
  · rw [v2 x hx]

private theorem frac_mem {t : ℝ} (ht : 0 < t) : 0 < t / (t + 1) ∧ t / (t + 1) < 1 := by
  have h1 : 0 < t + 1 := by linarith
  exact ⟨div_pos ht h1, by rw [div_lt_one h1]; linarith⟩

private theorem step_attained {η0 U m s α : ℝ} (hη : 0 < η0) (hm : 0 < m) (hs : 0 < s)
    (hα : α = s ^ 3 / (s ^ 3 + 1)) :
    poiseuilleEnergy1D 1 η0 (twoLevelStepH 1 m (s ^ 2) (1 - α))
      (fun x => 6 * η0 * U * (twoLevelStepH 1 m (s ^ 2) (1 - α) x -
          ((1 - α) * m⁻¹ ^ 2 + α * (s ^ 2 * m)⁻¹ ^ 2) /
            ((1 - α) * m⁻¹ ^ 3 + α * (s ^ 2 * m)⁻¹ ^ 3)) /
        (twoLevelStepH 1 m (s ^ 2) (1 - α) x) ^ 3) =
      η0 * U ^ 2 / m * (3 * ((s ^ 2 - 1) / (s ^ 3 + 1)) ^ 2) := by
  subst hα
  obtain ⟨a0, a1⟩ := frac_mem (pow_pos hs 3)
  exact (step_poiseuille a0 a1 _).trans (step_energy_psi hη hm hs)
/-! ### Smooth test functions for the wide rectangle -/

private theorem bump {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧
      (∀ x, x ≤ a + δ / 4 * (b - a) ∨ b - δ / 4 * (b - a) ≤ x → β x = 0) ∧
      (1 - δ) * (b - a) ≤ ∫ x in Set.Ioo a b, β x := by
  have w : 0 < b - a := sub_pos.2 hab
  have dw : 0 < δ * (b - a) := mul_pos hδ w
  have dw1 : 0 < (1 - δ) * (b - a) := mul_pos (by linarith) w
  obtain ⟨f, hf1, hf2⟩ : ∃ f : ContDiffBump ((a + b) / 2 : ℝ),
      f.rIn = (1 - δ) * (b - a) / 2 ∧ f.rOut = (1 - δ / 2) * (b - a) / 2 :=
    ⟨⟨(1 - δ) * (b - a) / 2, (1 - δ / 2) * (b - a) / 2, by linarith, by linarith⟩, rfl, rfl⟩
  have hfc : ContDiff ℝ ∞ f := f.contDiff
  refine ⟨f, hfc, fun x => ⟨f.nonneg, f.le_one⟩, fun x hx => f.zero_of_le_dist ?_, ?_⟩
  · rw [hf2, Real.dist_eq]
    rcases hx with hx | hx
    · rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
    · refine le_trans ?_ (le_abs_self _)
      linarith
  · have hsub : Set.Ioo ((a + b) / 2 - f.rIn) ((a + b) / 2 + f.rIn) ⊆ Set.Ioo a b := by
      refine Set.Ioo_subset_Ioo ?_ ?_ <;> rw [hf1] <;> linarith
    have hint : IntegrableOn f (Set.Ioo a b) volume :=
      (hfc.continuous.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioo_subset_Icc_self
    have e1 : ∫ _x in Set.Ioo ((a + b) / 2 - f.rIn) ((a + b) / 2 + f.rIn), (1 : ℝ) =
        (1 - δ) * (b - a) := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [f.rIn_pos]), hf1,
        smul_eq_mul]
      ring
    have e2 : ∫ x in Set.Ioo ((a + b) / 2 - f.rIn) ((a + b) / 2 + f.rIn), f x =
        ∫ _x in Set.Ioo ((a + b) / 2 - f.rIn) ((a + b) / 2 + f.rIn), (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      refine f.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    rw [← e1, ← e2]
    exact setIntegral_mono_set hint (Eventually.of_forall fun x => f.nonneg)
      (Eventually.of_forall hsub)

private theorem primitive {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {e e' : ℝ} (he : 0 < e) (he' : 0 < e')
    (h1 : ∀ x, x ≤ e → g x = 0) (h2 : ∀ x, 1 - e' ≤ x → g x = 0)
    (h3 : ∫ x in Set.Ioo (0 : ℝ) 1, g x = 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, HasDerivAt ψ (g x) x) ∧
      (∀ x, x ≤ e → ψ x = 0) ∧ (∀ x, 1 - e' ≤ x → ψ x = 0) := by
  have hc := hg.continuous
  obtain ⟨ψ, hd, hψ⟩ : ∃ ψ : ℝ → ℝ, (∀ x, HasDerivAt ψ (g x) x) ∧
      (∀ u, ψ u = ∫ t in (0 : ℝ)..u, g t) :=
    ⟨fun u => ∫ t in (0 : ℝ)..u, g t, fun x => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt,
      fun u => rfl⟩
  have hderiv : deriv ψ = g := funext fun x => (hd x).deriv
  have z01 : ∫ t in (0 : ℝ)..1, g t = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, h3]
  refine ⟨ψ, contDiff_infty_iff_deriv.2
    ⟨fun x => (hd x).differentiableAt, by rw [hderiv]; exact hg⟩, hd, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hψ]
    have h4 : ∫ t in (0 : ℝ)..x, g t = ∫ _t in (0 : ℝ)..x, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => h1 t (ht.2.trans (sup_le he.le hx))
    rw [h4, intervalIntegral.integral_zero]
  · rw [hψ, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 x), z01, zero_add]
    have h4 : ∫ t in (1 : ℝ)..x, g t = ∫ _t in (1 : ℝ)..x, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht =>
        h2 t (le_trans (le_inf (by linarith) hx) ht.1)
    rw [h4, intervalIntegral.integral_zero]

private theorem scale_int {B : ℝ} (hB : 0 < B) (F : ℝ → ℝ) :
    ∫ y in Set.Ioo (0 : ℝ) B, F (y / B) = B * ∫ y in Set.Ioo (0 : ℝ) 1, F y := by
  have h1 : ∫ y in Set.Ioo (0 : ℝ) B, F (y / B) = ∫ y in (0 : ℝ)..B, F (y / B) := by
    rw [intervalIntegral.integral_of_le hB.le, integral_Ioc_eq_integral_Ioo]
  have h2 : ∫ y in Set.Ioo (0 : ℝ) 1, F y = ∫ y in (0 : ℝ)..1, F y := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [h1, h2, intervalIntegral.integral_comp_div F hB.ne', zero_div, div_self hB.ne',
    smul_eq_mul]

private theorem rect_area {B : ℝ} (hB : 0 < B) :
    area2 (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B) = B := by
  have h1 : (volume : Measure E2) (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B) =
      ENNReal.ofReal B := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
      sub_zero, ENNReal.ofReal_one, one_mul]
  unfold area2
  rw [measureReal_def, h1, ENNReal.toReal_ofReal hB.le]

private theorem rect_bdd (B : ℝ) :
    Bornology.IsBounded (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B) :=
  (Metric.isBounded_Ioo _ _).prod (Metric.isBounded_Ioo _ _)

private theorem area_pos_of_rect {a b c d B : ℝ} (hab : a < b) (hcd : c < d) {S : Set E2}
    (h1 : Set.Ioo a b ×ˢ Set.Ioo c d ⊆ S) (h2 : S ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B) :
    0 < area2 S := by
  have p : 0 < (volume : Measure E2) (Set.Ioo a b ×ˢ Set.Ioo c d) :=
    (isOpen_Ioo.prod isOpen_Ioo).measure_pos _
      ((Set.nonempty_Ioo.2 hab).prod (Set.nonempty_Ioo.2 hcd))
  exact ENNReal.toReal_pos (lt_of_lt_of_le p (measure_mono h1)).ne'
    (lt_of_le_of_lt (measure_mono h2) (rect_bdd B).measure_lt_top).ne

/-- Everything about the one-dimensional optimal profile that does not depend on the width. -/
private theorem profile {s m κ δ : ℝ} (hs : 0 < s) (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (g ψ : ℝ → ℝ) (e e' : ℝ), 0 < e ∧ 0 < e' ∧ ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x, HasDerivAt ψ (g x) x) ∧ (∀ x, x ≤ e → ψ x = 0) ∧ (∀ x, 1 - e' ≤ x → ψ x = 0) ∧
      (∫ x in Set.Ioo (0 : ℝ) 1,
        (if x < s ^ 3 / (s ^ 3 + 1) then s ^ 2 * m else m) * g x) =
        κ * (s ^ 2 - 1) / (m ^ 2 * (s ^ 3 + 1) ^ 2) * (s ^ 2 * m - m) ∧
      (∫ x in Set.Ioo (0 : ℝ) 1,
        (if x < s ^ 3 / (s ^ 3 + 1) then s ^ 2 * m else m) ^ 3 * g x ^ 2) * (1 - δ) ≤
        κ ^ 2 * (s ^ 2 - 1) ^ 2 / (m * (s ^ 3 + 1) ^ 2) := by
  have hs3 : 0 < s ^ 3 := pow_pos hs 3
  have hsm : 0 < s ^ 2 * m := by positivity
  obtain ⟨a0, a1⟩ := frac_mem hs3
  have a2 : 1 - s ^ 3 / (s ^ 3 + 1) = 1 / (s ^ 3 + 1) := by
    have : s ^ 3 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have K := fun I1 I2 : ℝ => K1_alg (κ := κ) (δ := δ) (I1 := I1) (I2 := I2) hs hm hδ1
  rw [← a2] at K
  generalize s ^ 3 / (s ^ 3 + 1) = α at a0 a1 a2 K ⊢
  generalize κ * (s ^ 2 - 1) / (m ^ 2 * (s ^ 3 + 1) ^ 2) = Λ at K ⊢
  have d1 : 0 < δ * α := mul_pos hδ a0
  have d2 : 0 < δ * (1 - α) := mul_pos hδ (by linarith)
  have d3 : δ * α < α := by nlinarith [mul_pos (sub_pos.2 hδ1) a0]
  have d4 : δ * (1 - α) < 1 - α := by
    nlinarith [mul_pos (sub_pos.2 hδ1) (sub_pos.2 a1)]
  obtain ⟨β1, b1c, b1b, b1z, b1i⟩ := bump a0 hδ hδ1
  obtain ⟨β2, b2c, b2b, b2z, b2i⟩ := bump a1 hδ hδ1
  have int1 : IntegrableOn β1 (Set.Ioo 0 1) volume :=
    (b1c.continuous.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  have int2 : IntegrableOn β2 (Set.Ioo 0 1) volume :=
    (b2c.continuous.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  have L1 : (1 - δ) * α ≤ ∫ x in Set.Ioo (0 : ℝ) 1, β1 x := by
    have h1 : ∫ x in Set.Ioo (0 : ℝ) α, β1 x ≤ ∫ x in Set.Ioo (0 : ℝ) 1, β1 x :=
      setIntegral_mono_set int1 (Eventually.of_forall fun x => (b1b x).1)
        (Eventually.of_forall (Set.Ioo_subset_Ioo_right a1.le))
    rw [sub_zero] at b1i
    exact b1i.trans h1
  have L2 : (1 - δ) * (1 - α) ≤ ∫ x in Set.Ioo (0 : ℝ) 1, β2 x :=
    b2i.trans (setIntegral_mono_set int2 (Eventually.of_forall fun x => (b2b x).1)
      (Eventually.of_forall (Set.Ioo_subset_Ioo_left a0.le)))
  have P1 : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, β1 x :=
    lt_of_lt_of_le (mul_pos (by linarith) a0) L1
  have P2 : 0 < ∫ x in Set.Ioo (0 : ℝ) 1, β2 x :=
    lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) L2
  generalize hI1 : ∫ x in Set.Ioo (0 : ℝ) 1, β1 x = I1 at L1 P1
  generalize hI2 : ∫ x in Set.Ioo (0 : ℝ) 1, β2 x = I2 at L2 P2
  have gc : ContDiff ℝ ∞ (fun x => Λ * (β1 x / I1 - β2 x / I2)) :=
    contDiff_const.mul ((b1c.div_const I1).sub (b2c.div_const I2))
  have z1 : ∀ x, x ≤ δ / 4 * α → Λ * (β1 x / I1 - β2 x / I2) = 0 := by
    intro x hx
    rw [b1z x (Or.inl (by linarith)), b2z x (Or.inl (by linarith))]
    ring
  have z2 : ∀ x, 1 - δ / 4 * (1 - α) ≤ x → Λ * (β1 x / I1 - β2 x / I2) = 0 := by
    intro x hx
    rw [b1z x (Or.inr (by linarith)), b2z x (Or.inr (by linarith))]
    ring
  have lin : ∀ A B : ℝ, ∫ x in Set.Ioo (0 : ℝ) 1, (A * β1 x + B * β2 x) = A * I1 + B * I2 := by
    intro A B
    have j1 : Integrable (fun x => A * β1 x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      Integrable.const_mul int1 A
    have j2 : Integrable (fun x => B * β2 x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      Integrable.const_mul int2 B
    rw [integral_add j1 j2, integral_const_mul, integral_const_mul, hI1, hI2]
  have z3 : ∫ x in Set.Ioo (0 : ℝ) 1, Λ * (β1 x / I1 - β2 x / I2) = 0 := by
    have e1 : ∫ x in Set.Ioo (0 : ℝ) 1, Λ * (β1 x / I1 - β2 x / I2) =
        ∫ x in Set.Ioo (0 : ℝ) 1, (Λ / I1 * β1 x + -(Λ / I2) * β2 x) :=
      int_congr fun x => by ring
    rw [e1, lin, neg_mul, div_mul_cancel₀ _ P1.ne', div_mul_cancel₀ _ P2.ne', add_neg_cancel]
  obtain ⟨ψ, ψc, ψd, ψ0, ψ1⟩ := primitive gc (e := δ / 4 * α) (e' := δ / 4 * (1 - α))
    (by linarith) (by linarith) z1 z2 z3
  have hcs : ∀ x, (β2 x = 0 ∧ (if x < α then s ^ 2 * m else m) = s ^ 2 * m) ∨
      (β1 x = 0 ∧ (if x < α then s ^ 2 * m else m) = m) := by
    intro x
    by_cases hx : x < α
    · exact Or.inl ⟨b2z x (Or.inl (by linarith)), ite_eq_left hx⟩
    · have hx' := not_lt.1 hx
      exact Or.inr ⟨b1z x (Or.inr (by linarith)), ite_eq_right hx⟩
  refine ⟨fun x => Λ * (β1 x / I1 - β2 x / I2), ψ, δ / 4 * α, δ / 4 * (1 - α), ?_, ?_, gc, ψc, ψd, ψ0, ψ1, ?_, ?_⟩
  · linarith
  · linarith
  · have e1 : ∫ x in Set.Ioo (0 : ℝ) 1, (if x < α then s ^ 2 * m else m) *
          (Λ * (β1 x / I1 - β2 x / I2)) =
        ∫ x in Set.Ioo (0 : ℝ) 1, (Λ * (s ^ 2 * m) / I1 * β1 x + -(Λ * m / I2) * β2 x) := by
      refine int_congr fun x => ?_
      rw [step_g (hcs x)]
      ring
    refine e1.trans ?_
    rw [lin, neg_mul, div_mul_cancel₀ _ P1.ne', div_mul_cancel₀ _ P2.ne']
    ring
  · have h1 : ∫ x in Set.Ioo (0 : ℝ) 1, (if x < α then s ^ 2 * m else m) ^ 3 *
          (Λ * (β1 x / I1 - β2 x / I2)) ^ 2 ≤
        ∫ x in Set.Ioo (0 : ℝ) 1, ((s ^ 2 * m) ^ 3 * Λ ^ 2 / I1 ^ 2 * β1 x +
          m ^ 3 * Λ ^ 2 / I2 ^ 2 * β2 x) := by
      have j1 : Integrable (fun x => (s ^ 2 * m) ^ 3 * Λ ^ 2 / I1 ^ 2 * β1 x)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) := Integrable.const_mul int1 _
      have j2 : Integrable (fun x => m ^ 3 * Λ ^ 2 / I2 ^ 2 * β2 x)
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) := Integrable.const_mul int2 _
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (j1.add j2)
        (Eventually.of_forall fun x => ?_)
      · have : 0 < (if x < α then s ^ 2 * m else m) := by split_ifs <;> assumption
        exact mul_nonneg (pow_nonneg this.le 3) (sq_nonneg _)
      · exact step_g2 hsm hm (b1b x).1 (b1b x).2 (b2b x).1 (b2b x).2 (hcs x)
    have h2 : (s ^ 2 * m) ^ 3 * Λ ^ 2 / I1 ^ 2 * I1 + m ^ 3 * Λ ^ 2 / I2 ^ 2 * I2 =
        (s ^ 2 * m) ^ 3 * Λ ^ 2 / I1 + m ^ 3 * Λ ^ 2 / I2 := by
      have n1 := P1.ne'
      have n2 := P2.ne'
      field_simp
    rw [lin, h2] at h1
    exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans (K I1 I2 L1 L2)

/-- Lower bound for the incompressible energy on a wide rectangle, by a smooth test function. -/
private theorem rect_lower {η0 U s m r ε : ℝ} (hη : 0 < η0) (hU : 0 < U) (hs : 1 < s)
    (hsr : s ^ 2 ≤ r) (hm : 0 < m) (hε : 0 < ε) :
    ∃ (B : ℝ) (h : E2 → ℝ), 0 < B ∧
      FilmBounds (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B) h m r ∧
      0 < area2 {z ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B | h z = m} ∧
      0 < area2 {z ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B | h z = r * m} ∧
      ∀ (p_inc : E2 → ℝ) (gp_inc : E2 → E2),
        IsLinearReynolds (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B) η0 h U p_inc gp_inc →
        B * (12 * η0 * (η0 * U ^ 2 / m * (3 * ((s ^ 2 - 1) / (s ^ 3 + 1)) ^ 2)) -
            12 * η0 * (η0 * U ^ 2 / m * ε)) ≤
          ∫ z in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B, (h z) ^ 3 * sqNorm2 (gp_inc z) := by
  have s0 : 0 < s := by linarith
  have ss : 1 < s ^ 2 := by nlinarith
  have hr1 : 1 < r := lt_of_lt_of_le ss hsr
  have hsm : 0 < s ^ 2 * m := by positivity
  have hmsm : m ≤ s ^ 2 * m := le_mul_of_one_le_left hm.le ss.le
  have hsmr : s ^ 2 * m ≤ r * m := mul_le_mul_of_nonneg_right hsr hm.le
  have JA := J_alg (κ := 6 * η0 * U) s0 hm
  rw [← T_alg (U := U) hη hm s0]
  have hT : 0 < (6 * η0 * U) ^ 2 * (s ^ 2 - 1) ^ 2 / (m * (s ^ 3 + 1) ^ 2) := by
    have h1 : 0 < s ^ 2 - 1 := by linarith
    have h2 : 0 < (s ^ 2 - 1) ^ 2 := pow_pos h1 2
    have h3 : 0 < (6 * η0 * U) ^ 2 := by positivity
    exact div_pos (mul_pos h3 h2) (by positivity)
  have PR := fun (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) =>
    profile (κ := 6 * η0 * U) s0 hm h0 h1
  generalize (6 * η0 * U) ^ 2 * (s ^ 2 - 1) ^ 2 / (m * (s ^ 3 + 1) ^ 2) = T at hT JA PR ⊢
  have hE : 0 < 12 * η0 * (η0 * U ^ 2 / m * ε) := by positivity
  generalize 12 * η0 * (η0 * U ^ 2 / m * ε) = E at hE ⊢
  obtain ⟨δ, hδ, hδ2, hδT⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 4 * δ * T ≤ E / 2 := by
    refine ⟨min (1 / 2) (E / (8 * T)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    have h1 : min (1 / 2) (E / (8 * T)) ≤ E / (8 * T) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hδ1 : δ < 1 := by linarith
  obtain ⟨g, ψ, e, e', he, he', gc, ψc, ψd, ψ0, ψ1, PJ, PK⟩ := PR δ hδ hδ1
  obtain ⟨a0, a1⟩ := frac_mem (pow_pos s0 3)
  generalize s ^ 3 / (s ^ 3 + 1) = α at a0 a1 PJ PK
  generalize 6 * η0 * U * (s ^ 2 - 1) / (m ^ 2 * (s ^ 3 + 1) ^ 2) = Λ at PJ JA
  obtain ⟨χ, χc, χb, χz, χi⟩ := bump (a := 0) (b := 1) zero_lt_one hδ hδ1
  have χd : ∀ y, HasDerivAt χ (deriv χ y) y := fun y =>
    ((contDiff_infty_iff_deriv.1 χc).1 y).hasDerivAt
  have χdc : Continuous (deriv χ) := (contDiff_infty_iff_deriv.1 χc).2.continuous
  have χz0 : ∀ y, y < δ / 4 → χ y = 0 := fun y hy => χz y (Or.inl (by linarith))
  have χz1 : ∀ y, 1 - δ / 4 ≤ y → χ y = 0 := fun y hy => χz y (Or.inr (by linarith))
  have χdz : ∀ y, y < δ / 4 → deriv χ y = 0 := by
    intro y hy
    have h1 : χ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hy] with t ht
      exact χz0 t ht
    rw [h1.deriv_eq, deriv_const]
  -- the step profile
  obtain ⟨st, hst⟩ : ∃ st : ℝ → ℝ, ∀ x, st x = if x < α then s ^ 2 * m else m :=
    ⟨fun x => if x < α then s ^ 2 * m else m, fun x => rfl⟩
  simp only [← hst] at PJ PK
  have st0 : ∀ x, m ≤ st x ∧ st x ≤ s ^ 2 * m := by
    intro x
    rw [hst]
    split_ifs
    · exact ⟨hmsm, le_rfl⟩
    · exact ⟨le_rfl, hmsm⟩
  have stp : ∀ x, 0 < st x := fun x => lt_of_lt_of_le hm (st0 x).1
  have stm : Measurable st := by
    have h1 : st = fun x => if x < α then s ^ 2 * m else m := funext hst
    rw [h1]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  have ist : ∀ f : ℝ → ℝ, Continuous f →
      Integrable (fun x => st x ^ 3 * f x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro f hf
    have h1 : Integrable f (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      (hf.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self
    refine h1.bdd_mul (c := (s ^ 2 * m) ^ 3) (stm.pow_const 3).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (stp x).le 3)]
    exact pow_le_pow_left₀ (stp x).le (st0 x).2 3
  -- the numbers
  have hK1 : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1, st x ^ 3 * g x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (pow_nonneg (stp x).le 3) (sq_nonneg _)
  have hK2 : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1, st x ^ 3 * ψ x ^ 2 :=
    integral_nonneg fun x => mul_nonneg (pow_nonneg (stp x).le 3) (sq_nonneg _)
  have hN : 0 ≤ ∫ y in Set.Ioo (0 : ℝ) 1, deriv χ y ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hX : 1 - δ ≤ ∫ y in Set.Ioo (0 : ℝ) 1, χ y := by
    have h1 := χi
    rw [sub_zero, mul_one] at h1
    exact h1
  have hY : ∫ y in Set.Ioo (0 : ℝ) 1, χ y ^ 2 ≤ 1 := by
    have h1 : ∫ y in Set.Ioo (0 : ℝ) 1, χ y ^ 2 ≤ ∫ _y in Set.Ioo (0 : ℝ) 1, (1 : ℝ) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg (χ y))
        (integrable_const _) (Eventually.of_forall fun y => ?_)
      exact pow_le_one₀ (χb y).1 (χb y).2
    rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, smul_eq_mul] at h1
    linarith
  -- the width
  obtain ⟨B, hB1, hBN⟩ : ∃ B : ℝ, 1 ≤ B ∧
      (∫ x in Set.Ioo (0 : ℝ) 1, st x ^ 3 * ψ x ^ 2) *
        (∫ y in Set.Ioo (0 : ℝ) 1, deriv χ y ^ 2) ≤ E / 2 * B := by
    have h1 := mul_nonneg hK2 hN
    refine ⟨1 + 2 * ((∫ x in Set.Ioo (0 : ℝ) 1, st x ^ 3 * ψ x ^ 2) *
        (∫ y in Set.Ioo (0 : ℝ) 1, deriv χ y ^ 2)) / E, ?_, ?_⟩
    · have : 0 ≤ 2 * ((∫ x in Set.Ioo (0 : ℝ) 1, st x ^ 3 * ψ x ^ 2) *
        (∫ y in Set.Ioo (0 : ℝ) 1, deriv χ y ^ 2)) / E := div_nonneg (by linarith) hE.le
      linarith
    · exact width_alg hE h1
  have hB : 0 < B := by linarith
  have hy0 : 0 < δ / 4 * B := by positivity
  have hyB : δ / 4 * B < B := by nlinarith [mul_pos (sub_pos.2 hδ1) hB]
  obtain ⟨h, hh⟩ : ∃ h : E2 → ℝ, ∀ z, h z = if z.2 < δ / 4 * B then r * m else st z.1 :=
    ⟨fun z => if z.2 < δ / 4 * B then r * m else st z.1, fun z => rfl⟩
  have hhb : ∀ z, m ≤ h z ∧ h z ≤ r * m := by
    intro z
    rw [hh]
    split_ifs
    · exact ⟨hmsm.trans hsmr, le_rfl⟩
    · exact ⟨(st0 _).1, (st0 _).2.trans hsmr⟩
  have hhm : Measurable h := by
    have h1 : h = fun z => if z.2 < δ / 4 * B then r * m else st z.1 := funext hh
    rw [h1]
    exact Measurable.ite (measurable_snd measurableSet_Iio) measurable_const
      (stm.comp measurable_fst)
  have FB : FilmBounds (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B) h m r :=
    ⟨hm, hr1.le, hhm.aestronglyMeasurable, Eventually.of_forall hhb⟩
  refine ⟨B, h, hB, FB, ?_, ?_, ?_⟩
  · refine area_pos_of_rect (B := B) a1 hyB (fun z hz => ?_) (fun z hz => hz.1)
    refine ⟨⟨⟨a0.trans hz.1.1, hz.1.2⟩, ⟨hy0.trans hz.2.1, hz.2.2⟩⟩, ?_⟩
    show h z = m
    rw [hh, ite_eq_right (not_lt.2 hz.2.1.le), hst, ite_eq_right (not_lt.2 hz.1.1.le)]
  · refine area_pos_of_rect (B := B) zero_lt_one hy0 (fun z hz => ?_) (fun z hz => hz.1)
    refine ⟨⟨hz.1, ⟨hz.2.1, hz.2.2.trans hyB⟩⟩, ?_⟩
    show h z = r * m
    rw [hh, ite_eq_left hz.2.2]
  intro p_inc gp_inc hLIN
  -- the test function
  obtain ⟨φ, hφ⟩ : ∃ φ : E2 → ℝ, ∀ z, φ z = ψ z.1 * χ (z.2 / B) :=
    ⟨fun z => ψ z.1 * χ (z.2 / B), fun z => rfl⟩
  have hφe : φ = fun z => ψ z.1 * χ (z.2 / B) := funext hφ
  have hgr : ∀ z, grad2 φ z =
      (g z.1 * χ (z.2 / B), ψ z.1 * (deriv χ (z.2 / B) * (1 / B))) := by
    intro z
    rw [hφe]
    have q1 : HasDerivAt (fun y : ℝ => y / B) (1 / B) z.2 := (hasDerivAt_id z.2).div_const B
    have q2 : HasDerivAt (fun y : ℝ => χ (y / B)) (deriv χ (z.2 / B) * (1 / B)) z.2 :=
      HasDerivAt.comp (h₂ := χ) (h := fun y : ℝ => y / B) z.2 (χd (z.2 / B)) q1
    have q3 : HasDerivAt (fun x : ℝ => ψ x * χ (z.2 / B)) (g z.1 * χ (z.2 / B)) z.1 :=
      (ψd z.1).mul_const _
    have q4 : HasDerivAt (fun y : ℝ => ψ z.1 * χ (y / B))
        (ψ z.1 * (deriv χ (z.2 / B) * (1 / B))) z.2 := q2.const_mul _
    exact Prod.ext q3.deriv q4.deriv
  have hsupp : ∀ z, φ z ≠ 0 →
      z ∈ Set.Icc e (1 - e') ×ˢ Set.Icc (δ / 4 * B) ((1 - δ / 4) * B) := by
    intro z hz
    rw [hφ] at hz
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> by_contra hc <;> rw [not_le] at hc <;> apply hz
    · rw [ψ0 _ hc.le, zero_mul]
    · rw [ψ1 _ hc.le, zero_mul]
    · rw [χz0 _ ((div_lt_iff₀ hB).2 hc), mul_zero]
    · rw [χz1 _ ((le_div_iff₀ hB).2 hc.le), mul_zero]
  have hKc : IsCompact (Set.Icc e (1 - e') ×ˢ Set.Icc (δ / 4 * B) ((1 - δ / 4) * B)) :=
    isCompact_Icc.prod isCompact_Icc
  have hTF : IsTestFun (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B) φ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hφe]
      exact (ψc.comp contDiff_fst).mul (χc.comp (contDiff_snd.div_const B))
    · exact HasCompactSupport.intro hKc fun z hz => by
        by_contra hc
        exact hz (hsupp z hc)
    · refine (closure_minimal (fun z hz => hsupp z hz) hKc.isClosed).trans ?_
      intro z hz
      have h1 : (1 - δ / 4) * B < B := by nlinarith [mul_pos hδ hB]
      exact ⟨⟨lt_of_lt_of_le he hz.1.1, lt_of_le_of_lt hz.1.2 (by linarith)⟩,
        ⟨lt_of_lt_of_le hy0 hz.2.1, lt_of_le_of_lt hz.2.2 h1⟩⟩
  have hφ1 := IsInH01.of_testFun hTF
  have w := hLIN.weak_eq _ _ hφ1
  -- pointwise forms
  have hcase : ∀ z : E2, (χ (z.2 / B) = 0 ∧ deriv χ (z.2 / B) = 0) ∨ h z = st z.1 := by
    intro z
    by_cases hz : z.2 < δ / 4 * B
    · have h1 : z.2 / B < δ / 4 := (div_lt_iff₀ hB).2 hz
      exact Or.inl ⟨χz0 _ h1, χdz _ h1⟩
    · right; rw [hh, ite_eq_right hz]
  have P1 : ∀ z : E2, h z * (grad2 φ z).1 = (st z.1 * g z.1) * χ (z.2 / B) := by
    intro z
    rw [hgr]
    show h z * (g z.1 * χ (z.2 / B)) = _
    rcases hcase z with ⟨h1, -⟩ | h1
    · rw [h1]; ring
    · rw [h1]; ring
  have P2 : ∀ z : E2, (h z) ^ 3 * sqNorm2 (grad2 φ z) =
      (st z.1 ^ 3 * g z.1 ^ 2) * χ (z.2 / B) ^ 2 +
        (st z.1 ^ 3 * ψ z.1 ^ 2) * (deriv χ (z.2 / B) * (1 / B)) ^ 2 := by
    intro z
    rw [hgr]
    show (h z) ^ 3 * ((g z.1 * χ (z.2 / B)) ^ 2 +
      (ψ z.1 * (deriv χ (z.2 / B) * (1 / B))) ^ 2) = _
    rcases hcase z with ⟨h1, h2⟩ | h1
    · rw [h1, h2]; ring
    · rw [h1]; ring
  -- integrals of the test function
  have I1 : ∫ z in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B, h z * (grad2 φ z).1 =
      (∫ x in Set.Ioo (0 : ℝ) 1, st x * g x) * (B * ∫ y in Set.Ioo (0 : ℝ) 1, χ y) := by
    rw [← scale_int hB χ]
    exact (int_congr P1).trans (setIntegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ)) (fun x => st x * g x) (fun y => χ (y / B)) _ _)
  have cont1 : Continuous (fun y : ℝ => χ (y / B) ^ 2) :=
    (χc.continuous.comp (continuous_id.div_const B)).pow 2
  have cont2 : Continuous (fun y : ℝ => (deriv χ (y / B) * (1 / B)) ^ 2) :=
    ((χdc.comp (continuous_id.div_const B)).mul continuous_const).pow 2
  have intB : ∀ f : ℝ → ℝ, Continuous f →
      Integrable f (volume.restrict (Set.Ioo (0 : ℝ) B)) := fun f hf =>
    (hf.integrableOn_Icc (a := 0) (b := B)).mono_set Set.Ioo_subset_Icc_self
  have mulI : ∀ f k : ℝ → ℝ, Integrable f (volume.restrict (Set.Ioo (0 : ℝ) 1)) →
      Integrable k (volume.restrict (Set.Ioo (0 : ℝ) B)) →
      Integrable (fun z : E2 => f z.1 * k z.2)
        (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B)) := by
    intro f k hf hk
    have h1 := hf.mul_prod hk
    rw [Measure.prod_restrict] at h1
    exact h1
  have I2 : ∫ z in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B, (h z) ^ 3 * sqNorm2 (grad2 φ z) =
      (∫ x in Set.Ioo (0 : ℝ) 1, st x ^ 3 * g x ^ 2) *
          (B * ∫ y in Set.Ioo (0 : ℝ) 1, χ y ^ 2) +
        (∫ x in Set.Ioo (0 : ℝ) 1, st x ^ 3 * ψ x ^ 2) *
          ((∫ y in Set.Ioo (0 : ℝ) 1, deriv χ y ^ 2) / B) := by
    have m1 := mulI _ _ (ist (fun x => g x ^ 2) (gc.continuous.pow 2)) (intB _ cont1)
    have m2 := mulI _ _ (ist (fun x => ψ x ^ 2) (ψc.continuous.pow 2)) (intB _ cont2)
    have h1 : ∫ z in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B,
        (st z.1 ^ 3 * g z.1 ^ 2) * χ (z.2 / B) ^ 2 =
        (∫ x in Set.Ioo (0 : ℝ) 1, st x ^ 3 * g x ^ 2) *
          ∫ y in Set.Ioo (0 : ℝ) B, χ (y / B) ^ 2 :=
      setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun x => st x ^ 3 * g x ^ 2) (fun y => χ (y / B) ^ 2) _ _
    have h2 : ∫ z in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B,
        (st z.1 ^ 3 * ψ z.1 ^ 2) * (deriv χ (z.2 / B) * (1 / B)) ^ 2 =
        (∫ x in Set.Ioo (0 : ℝ) 1, st x ^ 3 * ψ x ^ 2) *
          ∫ y in Set.Ioo (0 : ℝ) B, (deriv χ (y / B) * (1 / B)) ^ 2 :=
      setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        (fun x => st x ^ 3 * ψ x ^ 2) (fun y => (deriv χ (y / B) * (1 / B)) ^ 2) _ _
    have h3 : ∫ y in Set.Ioo (0 : ℝ) B, χ (y / B) ^ 2 =
        B * ∫ y in Set.Ioo (0 : ℝ) 1, χ y ^ 2 := scale_int hB (fun y => χ y ^ 2)
    have h4 : ∫ y in Set.Ioo (0 : ℝ) B, (deriv χ (y / B) * (1 / B)) ^ 2 =
        (∫ y in Set.Ioo (0 : ℝ) 1, deriv χ y ^ 2) / B := by
      have h5 : ∫ y in Set.Ioo (0 : ℝ) 1, (deriv χ y * (1 / B)) ^ 2 =
          (1 / B) ^ 2 * ∫ y in Set.Ioo (0 : ℝ) 1, deriv χ y ^ 2 := by
        rw [← integral_const_mul]
        exact int_congr fun y => by ring
      refine (scale_int hB (fun y => (deriv χ y * (1 / B)) ^ 2)).trans ?_
      rw [h5]
      exact scale_alg hB
    refine (int_congr P2).trans ((integral_add m1 m2).trans ?_)
    rw [← h3, ← h4]
    exact congrArg₂ (fun a b => a + b) h1 h2
  -- completing the square
  have Q := quad FB hLIN.h01 hφ1 1
  have N := (h3sq_nonneg FB (fun z => gp_inc z - (1 : ℝ) • grad2 φ z)).trans_eq Q
  have sy : ∫ z in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B,
      (h z) ^ 3 * dot2 (grad2 φ z) (gp_inc z) =
      6 * η0 * U * ((∫ x in Set.Ioo (0 : ℝ) 1, st x * g x) *
        (B * ∫ y in Set.Ioo (0 : ℝ) 1, χ y)) := by
    rw [← I1, ← w]
    refine int_congr fun z => ?_
    show (h z) ^ 3 * ((grad2 φ z).1 * (gp_inc z).1 + (grad2 φ z).2 * (gp_inc z).2) =
      (h z) ^ 3 * ((gp_inc z).1 * (grad2 φ z).1 + (gp_inc z).2 * (grad2 φ z).2)
    ring
  rw [sy, I2, PJ] at N
  refine final_alg hT.le hδ hδ2 hX hY hK1 PK hB1 hE.le hBN hδT ?_
  have e1 : 2 * T * (B * ∫ y in Set.Ioo (0 : ℝ) 1, χ y) =
      2 * (Λ * (s ^ 2 * m - m)) * (6 * η0 * U) * (B * ∫ y in Set.Ioo (0 : ℝ) 1, χ y) := by
    rw [JA]
  rw [e1]
  linarith
/-- **Theorem 1(1a) (Elrod–Adams Hilbert-sphere identity, `p_a ≥ p_c`):**
For any weak solution `(p, θ)` of `(EA)` and linear reference `p_inc` of `(LIN)`,
`q = kirchhoffQ L ∘ p ∈ H_0^1(Ω)` satisfies eq. (8) for every bounded measurable slice shift
`h_star` and the exact Hilbert-sphere identity eq. (9). -/
theorem thm1_1_EA_hilbert_sphere
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2} {θ : E2 → ℝ}
    (hEA : IsWeakEA Ω L h U p gp θ)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω) :
    let q := fun z => kirchhoffQ L (p z)
    let gq := kirchhoffGrad L p gp
    IsInH01 Ω q gq ∧
    (∀ (h_star : ℝ → ℝ) (C : ℝ), Measurable h_star → (∀ y, |h_star y| ≤ C) →
      (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z)) =
        6 * L.η0 * U * (∫ z in Ω, (h z - h_star z.2) * (gq z).1) ∧
      6 * L.η0 * U * (∫ z in Ω, (h z - h_star z.2) * (gq z).1) =
        ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gq z)) ∧
    (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z - (1 / 2 : ℝ) • gp_inc z)) =
      (1 / 4) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z)) := by
  intro q gq
  have hq := q_mem hChain L hEA.p_h01 hEA.p_ge_pc
  have A := EA_eq hEA hChain hStamp
  have hB := (hLIN.weak_eq _ _ hq).symm
  refine ⟨hq, fun hs C hm hC => ⟨?_, ?_⟩, ?_⟩
  · exact A.trans (congrArg (fun t => 6 * L.η0 * U * t) (shift hΩ hh hq hm hC).symm)
  · exact (congrArg (fun t => 6 * L.η0 * U * t) (shift hΩ hh hq hm hC)).trans hB
  · refine (quad hh hq hLIN.h01 (1 / 2)).trans ?_
    have h1 := A.trans hB
    linarith

/-- **Theorem 1(1b) (Reynolds obstacle `(VI)` Hilbert-ball inequality, exact at `p_a = p_c`):**
For any weak solution `p` of `(VI)` and linear reference `p_inc` of `(LIN)`, `q ∈ H_0^1(Ω)`
obeys eq. (8)–(9) with `≤` (and exact `=` when `p_a = p_c`). -/
theorem thm1_1_VI_hilbert_ball
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hVI : IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    (hChain : HasSobolevChainRule Ω) :
    let q := fun z => kirchhoffQ L (p z)
    let gq := kirchhoffGrad L p gp
    IsInH01 Ω q gq ∧
    (∀ (h_star : ℝ → ℝ) (C : ℝ), Measurable h_star → (∀ y, |h_star y| ≤ C) →
      (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z)) ≤
        6 * L.η0 * U * (∫ z in Ω, (h z - h_star z.2) * (gq z).1) ∧
      6 * L.η0 * U * (∫ z in Ω, (h z - h_star z.2) * (gq z).1) =
        ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gq z)) ∧
    (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z - (1 / 2 : ℝ) • gp_inc z)) ≤
      (1 / 4) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z)) ∧
    (L.p_a = L.p_c →
      (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z)) =
        ∫ z in Ω, (h z) ^ 3 * dot2 (gp_inc z) (gq z) ∧
      (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gq z - (1 / 2 : ℝ) • gp_inc z)) =
        (1 / 4) * (∫ z in Ω, (h z) ^ 3 * sqNorm2 (gp_inc z))) := by
  intro q gq
  have hq := q_mem hChain L hVI.p_h01 hVI.p_ge_pc
  obtain ⟨A, A'⟩ := VI_le hVI hChain
  have hB := (hLIN.weak_eq _ _ hq).symm
  have h1 := A.trans hB.le
  refine ⟨hq, fun hs C hm hC => ⟨?_, ?_⟩, ?_, fun hac => ⟨?_, ?_⟩⟩
  · exact A.trans_eq (congrArg (fun t => 6 * L.η0 * U * t) (shift hΩ hh hq hm hC).symm)
  · exact (congrArg (fun t => 6 * L.η0 * U * t) (shift hΩ hh hq hm hC)).trans hB
  · refine (quad hh hq hLIN.h01 (1 / 2)).trans_le ?_
    linarith
  · exact (A' hac).trans hB
  · refine (quad hh hq hLIN.h01 (1 / 2)).trans ?_
    have h2 := (A' hac).trans hB
    linarith

/-- **Theorem 1(1c) (Positive-pressure truncation identity, eq. (10)):**
For both `(EA)` and `(VI)` at every `p_a ≥ p_c`, `q_+ = max(q, 0)` obeys exact equality
`∫_{Ω_+} h³ |∇q_+|² = 6 η_0 U ∫_{Ω_+} (h - h_*(y)) ∂_x q_+`. -/
theorem thm1_1_qplus
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    (hChain : HasSobolevChainRule Ω)
    (hPos : HasStampacchiaPosPart Ω) :
    let q := fun z => kirchhoffQ L (p z)
    let gq := kirchhoffGrad L p gp
    let Ωpos := {z ∈ Ω | L.p_a < p z}
    let gqPos := fun z => if 0 < q z then gq z else (0, 0)
    IsInH01 Ω (posPart q) gqPos ∧
    ∀ (h_star : ℝ → ℝ) (C : ℝ), Measurable h_star → (∀ y, |h_star y| ≤ C) →
      (∫ z in Ωpos, (h z) ^ 3 * sqNorm2 (gqPos z)) =
        6 * L.η0 * U * (∫ z in Ωpos, (h z - h_star z.2) * (gqPos z).1) := by
  intro q gq Ωpos gqPos
  obtain ⟨hp, hge⟩ := sol_base hSol
  have hm0 : MeasurableSet Ω := hΩ.isOpen.measurableSet
  have hq := q_mem hChain L hp hge
  have hqp : IsInH01 Ω (posPart (fun z => kirchhoffQ L (p z)))
      (fun z => if 0 < kirchhoffQ L (p z) then kirchhoffGrad L p gp z else (0, 0)) :=
    hPos _ _ hq
  have hφp : IsInH01 Ω (posPart (fun z => enthalpyPhi L (p z)))
      (fun z => if 0 < enthalpyPhi L (p z) then gPhi L p gp z else (0, 0)) :=
    hPos _ _ (phi_mem hChain L hp hge)
  have core := trunc_core hSol hge hφp
  have rest : ∀ F : E2 → ℝ, (∀ z, ¬ 0 < kirchhoffQ L (p z) → F z = 0) →
      ∫ z in Ω, F z = ∫ z in {z ∈ Ω | L.p_a < p z}, F z := by
    intro F hF
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hm0.nullMeasurableSet
      (fun z hz => hz.1) ?_
    filter_upwards [(ae_restrict_iff' hm0).1 hge] with z hz hz2
    refine hF z ?_
    rw [q_pos_iff L (hz hz2.1)]
    exact fun hlt => hz2.2 ⟨hz2.1, hlt⟩
  refine ⟨hqp, fun hs C hm hC => ?_⟩
  have r1 := rest (fun z => (h z) ^ 3 *
      sqNorm2 (if 0 < kirchhoffQ L (p z) then kirchhoffGrad L p gp z else (0, 0))) (by
    intro z hn
    show (h z) ^ 3 *
      sqNorm2 (if 0 < kirchhoffQ L (p z) then kirchhoffGrad L p gp z else (0, 0)) = 0
    rw [ite_eq_right hn]
    show (h z) ^ 3 * ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 0
    ring)
  have r2 := rest (fun z => (h z - hs z.2) *
      (if 0 < kirchhoffQ L (p z) then kirchhoffGrad L p gp z else (0, 0) : E2).1) (by
    intro z hn
    show (h z - hs z.2) *
      (if 0 < kirchhoffQ L (p z) then kirchhoffGrad L p gp z else (0, 0) : E2).1 = 0
    rw [ite_eq_right hn]
    show (h z - hs z.2) * (0 : ℝ) = 0
    rw [mul_zero])
  exact r1.symm.trans (core.trans (congrArg (fun t => 6 * L.η0 * U * t)
    ((shift hΩ hh hqp hm hC).symm.trans r2)))

/-- **Theorem 1(2) (Universal reduced Poiseuille dominance and sharp `1/3` ceiling, eq. (11)):**
For both `(EA)` and `(VI)` at all `p_a ≥ p_c`,
`D_P(q) ≤ D_P^{inc} ≤ 3 η_0 U² V(h) ≤ (η_0 U² A / h_min) Ψ(r)`. -/
theorem thm1_2_poiseuille_ceiling
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω) :
    let gq := kirchhoffGrad L p gp
    poiseuilleEnergy Ω L.η0 h gq ≤ poiseuilleEnergy Ω L.η0 h gp_inc ∧
    poiseuilleEnergy Ω L.η0 h gp_inc ≤ 3 * L.η0 * U ^ 2 * sliceVariance Ω h ∧
    3 * L.η0 * U ^ 2 * sliceVariance Ω h ≤ (L.η0 * U ^ 2 * area2 Ω / hMin) * psiBound r := by
  intro gq
  have e0 := L.η0_pos
  refine ⟨energy_le hh hSol hLIN hChain hStamp, inc_le_var hΩ hh hLIN, ?_⟩
  calc 3 * L.η0 * U ^ 2 * sliceVariance Ω h
      ≤ 3 * L.η0 * U ^ 2 * (area2 Ω * (hMin⁻¹ * (psiBound r / 3))) :=
        mul_le_mul_of_nonneg_left (var_le_psi hΩ hh) (by positivity)
    _ = L.η0 * U ^ 2 * area2 Ω / hMin * psiBound r := psi_out_alg hh.hMin_pos

/-- **Theorem 1(2) Sharpness (1D step attainment & 2D wide-rectangle supremum approach):**
(a) For `1 < r ≤ 4`, the 1D step bearing with pocket fraction `α_* = r^{3/2} / (r^{3/2} + 1)`
attains `D_P^{1D} = (η_0 U² L / h_min) Ψ(r)` identically.
(b) For every `r > 1` (including `r > 4` via a vanishing-area patch at height `r h_min`), and
every `ε > 0`, there exist `L, B > 0`, an admissible film `h` on `Ω = (0, L) × (0, B)` attaining
both `hMin` and `r * hMin` on positive-measure subsets, and a test function `φ ∈ H_0^1(Ω)` whose
Dirichlet lower bound on `D_P^{inc}` exceeds `(η_0 U² A / hMin) (Ψ(r) - ε)`. -/
theorem thm1_2_poiseuille_sharp
    {η0 U hMin r : ℝ} (hη : 0 < η0) (hU : 0 < U) (hh : 0 < hMin) (hr : 1 < r) :
    (r ≤ 4 →
      let α := r ^ ((3 : ℝ) / 2) / (r ^ ((3 : ℝ) / 2) + 1)
      let h1 := twoLevelStepH 1 hMin r (1 - α)
      let m2 := (1 - α) * hMin⁻¹ ^ 2 + α * (r * hMin)⁻¹ ^ 2
      let m3 := (1 - α) * hMin⁻¹ ^ 3 + α * (r * hMin)⁻¹ ^ 3
      let hstar := m2 / m3
      let p' := fun x => 6 * η0 * U * (h1 x - hstar) / (h1 x) ^ 3
      poiseuilleEnergy1D 1 η0 h1 p' = (η0 * U ^ 2 / hMin) * psiBound r) ∧
    (∀ ε > 0, ∃ (B : ℝ) (h : E2 → ℝ),
      0 < B ∧
      let Ω := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) B
      FilmBounds Ω h hMin r ∧
      0 < area2 {z ∈ Ω | h z = hMin} ∧
      0 < area2 {z ∈ Ω | h z = r * hMin} ∧
      ∀ (p_inc : E2 → ℝ) (gp_inc : E2 → E2),
        IsLinearReynolds Ω η0 h U p_inc gp_inc →
        (η0 * U ^ 2 * area2 Ω / hMin) * (psiBound r - ε) ≤
          poiseuilleEnergy Ω η0 h gp_inc) := by
  constructor
  · intro h4
    obtain ⟨s, hs, rfl⟩ := exists_sqrt hr.le
    have s0 : 0 < s := by linarith
    intro α h1 m2 m3 hstar p'
    have hα : α = s ^ 3 / (s ^ 3 + 1) := by
      show (s ^ 2) ^ ((3 : ℝ) / 2) / ((s ^ 2) ^ ((3 : ℝ) / 2) + 1) = _
      rw [rp s0]
    refine (step_attained (U := U) hη hh s0 hα).trans ?_
    rw [psi_lo s0 h4]
  · intro ε hε
    obtain ⟨s, hs, hsr, hψ⟩ : ∃ s : ℝ, 1 < s ∧ s ^ 2 ≤ r ∧
        psiBound r = 3 * ((s ^ 2 - 1) / (s ^ 3 + 1)) ^ 2 := by
      by_cases h4 : r ≤ 4
      · obtain ⟨s, hs, hrs⟩ := exists_sqrt hr.le
        have h1 : 1 < s := by
          rcases hs.lt_or_eq with h | h
          · exact h
          · exfalso; rw [hrs, ← h] at hr; norm_num at hr
        refine ⟨s, h1, hrs.ge, ?_⟩
        rw [hrs]
        exact psi_lo (by linarith) (by rw [← hrs]; exact h4)
      · refine ⟨2, by norm_num, by linarith [not_le.1 h4], ?_⟩
        unfold psiBound
        rw [ite_eq_right h4]
        norm_num
    obtain ⟨B, h, hB, h1, h2, h3, h5⟩ := rect_lower hη hU hs hsr hh hε
    refine ⟨B, h, hB, ?_⟩
    intro Ω
    refine ⟨h1, h2, h3, fun p_inc gp_inc hLIN => ?_⟩
    have h6 := mul_le_mul_of_nonneg_left (h5 p_inc gp_inc hLIN)
      (show (0 : ℝ) ≤ 1 / (12 * η0) by positivity)
    rw [out_alg hη hh, ← hψ] at h6
    have h7 : area2 Ω = B := rect_area hB
    rw [h7]
    exact h6

/-- **Theorem 1(3) (Sharp Cassels dissipation ratio, eq. (12)):**
Universally `D_P(q) ≤ D_P^{inc} ≤ 3 ((r-1)/(r+1))² D_C^{full}`; for `U > 0`,
`D_P(q) / D_C^{full} ≤ 3 ((r-1)/(r+1))² < 3`, attained in 1D at `α_C = r² / (r² + 1)`. -/
theorem thm1_3_cassels_ratio
    {Ω : Set E2} (hΩ : PlanarPad Ω)
    {L : ConstitutiveLaw} {h : E2 → ℝ} {hMin r U : ℝ}
    (hh : FilmBounds Ω h hMin r)
    {p : E2 → ℝ} {gp : E2 → E2}
    (hSol : (∃ θ, IsWeakEA Ω L h U p gp θ) ∨ IsWeakVI Ω L h U p gp)
    {p_inc : E2 → ℝ} {gp_inc : E2 → E2}
    (hLIN : IsLinearReynolds Ω L.η0 h U p_inc gp_inc)
    (hChain : HasSobolevChainRule Ω)
    (hStamp : HasStampacchiaLevelSet Ω) :
    let gq := kirchhoffGrad L p gp
    poiseuilleEnergy Ω L.η0 h gq ≤ poiseuilleEnergy Ω L.η0 h gp_inc ∧
    poiseuilleEnergy Ω L.η0 h gp_inc ≤ casselsRatio r * couetteFull Ω L.η0 h U ∧
    (0 < U → poiseuilleEnergy Ω L.η0 h gq / couetteFull Ω L.η0 h U ≤ casselsRatio r ∧
      casselsRatio r < 3) := by
  intro gq
  have e0 := L.η0_pos
  have r1 := hh.r_ge_one
  have E := energy_le hh hSol hLIN hChain hStamp
  have hc : 0 ≤ couetteFull Ω L.η0 h U := by
    unfold couetteFull
    refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
    filter_upwards [hh.ae_bounds] with z hz
    exact inv_nonneg.2 (hh.hMin_pos.le.trans hz.1)
  have hr0 : 0 ≤ casselsRatio r := by
    unfold casselsRatio
    positivity
  have K : poiseuilleEnergy Ω L.η0 h gp_inc ≤ casselsRatio r * couetteFull Ω L.η0 h U := by
    refine (inc_le_var hΩ hh hLIN).trans ?_
    calc 3 * L.η0 * U ^ 2 * sliceVariance Ω h
        ≤ 3 * L.η0 * U ^ 2 * (((r - 1) / (r + 1)) ^ 2 * ∫ z in Ω, (h z)⁻¹) :=
          mul_le_mul_of_nonneg_left (var_le_cassels hΩ hh) (by positivity)
      _ = casselsRatio r * couetteFull Ω L.η0 h U := by
          unfold casselsRatio couetteFull
          ring
  exact ⟨E, K, fun _ => ⟨div_le_of_le_mul₀ hc hr0 (E.trans K), cassels_lt r1⟩⟩

/-- Exact 1D attainment of the Cassels ratio `3 ((r-1)/(r+1))²` at pocket fraction
`α_C = r² / (r² + 1)` for `r > 1, U > 0`. -/
theorem thm1_3_cassels_sharp_1D
    {η0 U hMin r : ℝ} (hη : 0 < η0) (hU : 0 < U) (hh : 0 < hMin) (hr : 1 < r) :
    let α := r ^ 2 / (r ^ 2 + 1)
    let h1 := twoLevelStepH 1 hMin r (1 - α)
    let m2 := (1 - α) * hMin⁻¹ ^ 2 + α * (r * hMin)⁻¹ ^ 2
    let m3 := (1 - α) * hMin⁻¹ ^ 3 + α * (r * hMin)⁻¹ ^ 3
    let hstar := m2 / m3
    let p' := fun x => 6 * η0 * U * (h1 x - hstar) / (h1 x) ^ 3
    poiseuilleEnergy1D 1 η0 h1 p' / couetteFull1D 1 η0 h1 U = casselsRatio r := by
  intro α h1 m2 m3 hstar p'
  have r0 : 0 < r := by linarith
  obtain ⟨a0, a1⟩ := frac_mem (pow_pos r0 2)
  have E1 : poiseuilleEnergy1D 1 η0 h1 p' =
      1 / (12 * η0) * (α * ((r * hMin) ^ 3 *
          (6 * η0 * U * (r * hMin - hstar) / (r * hMin) ^ 3) ^ 2)
        + (1 - α) * (hMin ^ 3 * (6 * η0 * U * (hMin - hstar) / hMin ^ 3) ^ 2)) :=
    step_poiseuille a0 a1 hstar
  have E2 : couetteFull1D 1 η0 h1 U =
      η0 * U ^ 2 * (α * (r * hMin)⁻¹ + (1 - α) * hMin⁻¹) := step_couette a0 a1
  rw [E1, E2]
  exact step_energy_cassels hη hU hh r0

end LubricationLaws
