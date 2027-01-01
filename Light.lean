import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

/-!
# One bit under a per-input energy ceiling
IARN-001. Mathematical arguments and formal proofs by OpenAI models via Codex.
Research direction and custody: Nick Birrell. No human proof endorsement implied.
See README.md and the paper's Appendix B for scope and limitations.

Start at Light.Density.three_density and Light.Density.two_density.
See Light.Density.three_formula, Light.Density.two_formula, Light.Density.at_quarter,
Light.Density.separation, Light.probability_criterion and Light.all_outcomes.
-/
set_option autoImplicit false

/-! ## 1. LightCore -/
section LightCore
/-! Finite complex amplitude model. Each visible mode carries the vector of
amplitudes in an inaccessible environment. A common readout preserves all
column inner products, equivalently the moments tested by every linear L. -/
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def mass (x : I → E) : ℝ := ∑ i, ‖x i‖ ^ 2
omit [InnerProductSpace ℂ E] in
theorem mass_ge (x : I → E) : 0 ≤ mass x := Finset.sum_nonneg fun _ _ => sq_nonneg _
def corr (x y : I → E) (L : E →ₗ[ℂ] E) : ℂ := ∑ i, inner ℂ (x i) (L (y i))
theorem mass_re (x : I → E) : mass x = (corr x x LinearMap.id).re := by
  simp only [mass, corr, Complex.re_sum, id_apply]
  exact Finset.sum_congr rfl fun _ _ => norm_sq_eq_re_inner (𝕜 := ℂ) _
def joinR (x : I → E) (y : J → E) : I ⊕ J → E := Sum.elim x y
omit [InnerProductSpace ℂ E] in
@[simp] theorem mass_join (x : I → E) (y : J → E) :
    mass (joinR x y) = mass x + mass y := by
  simp [mass, joinR, Fintype.sum_sum_type]
@[simp] theorem corr_join (x y : I → E) (a b : J → E) (L : E →ₗ[ℂ] E) :
    corr (joinR x a) (joinR y b) L = corr x y L + corr a b L := by
  simp [corr, joinR, Fintype.sum_sum_type]
def Same (x y : I → E) (a b : J → E) : Prop :=
  ∀ L : E →ₗ[ℂ] E, corr x y L = corr a b L
theorem Same.mass_eq {x : I → E} {a : J → E} (h : Same x x a a) : mass x = mass a := by
  rw [mass_re, mass_re, h]

structure Readout (x y : I → E) (a b : J → E) : Prop where
  xx : Same x x a a
  yy : Same y y b b
  xy : Same x y a b
  yx : Same y x b a

structure Game (B S O P E : Type) where
  x : B → E
  y : B → E
  a : S × B → E
  b : S × B → E
  u : O → E
  v : O → E
  w : P → E
  z : P → E
namespace Game
variable (g : Game B S O P E)
def left := joinR g.x g.a
def right := joinR g.y g.b
def posOut := joinR g.u g.w
def negOut := joinR g.v g.z
def distance : ℝ := mass g.u - mass g.v
def marginal (x : B → E) (a : S × B → E) (i j : B) : ℂ :=
  inner ℂ (x i) (x j) + ∑ s, inner ℂ (a (s,i)) (a (s,j))
structure Valid (e : ℝ) : Prop where
  nx : mass g.x + mass g.a = 1
  ny : mass g.y + mass g.b = 1
  ax : mass g.a ≤ e
  ay : mass g.b ≤ e
  common : ∀ i j, marginal g.x g.a i j = marginal g.y g.b i j
  out : Readout g.left g.right g.posOut g.negOut

variable {g} {e : ℝ}
theorem Valid.ox (h : g.Valid e) : mass g.u + mass g.w = 1 := by
  have a := h.out.xx.mass_eq
  simp only [left, posOut, mass_join] at a
  exact a.symm.trans h.nx
theorem Valid.oy (h : g.Valid e) : mass g.v + mass g.z = 1 := by
  have a := h.out.yy.mass_eq
  simp only [right, negOut, mass_join] at a
  exact a.symm.trans h.ny
theorem Valid.trivial_bound (h : g.Valid e) : g.distance ≤ 1 := by
  unfold distance
  linarith [h.ox, mass_ge g.v, mass_ge g.w]
theorem Valid.weaken {t : ℝ} (h : g.Valid e) (le : e ≤ t) : g.Valid t :=
  ⟨h.nx,h.ny,h.ax.trans le,h.ay.trans le,h.common,h.out⟩
def difference (x y : B → E) (i : B) := ‖x i‖^2 - ‖y i‖^2
def radius (x y : B → E) := (∑ i, |difference x y i|) / 2
def Diag (x y : B → E) : Prop :=
  ∀ i j, i ≠ j → inner ℂ (x i) (x j) = inner ℂ (y i) (y j)
end Game
end
end Light
end LightCore

/-! ## 2. LightDouglas -/
section LightDouglas
/-!
# Bounded extension and defect operators for a finite complex Hilbert space

No rank assumption on the input family. Orthogonal projection is used to
extend from its image, while a linear section supplies preimages. The defect
is constructed via the spectral theorem, including its zero eigenvalues.
-/
noncomputable section
open LinearMap
namespace Light

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Extension by zero off the domain subspace. The output of the extension
belongs to the image of B, a fact needed in the second application. -/
theorem boundedExtension {U : Type*} [AddCommGroup U] [Module ℂ U]
    (A B : U →ₗ[ℂ] E) (γ : ℝ) (hγ : 0 ≤ γ)
    (h : ∀ u, ‖B u‖ ≤ γ * ‖A u‖) :
    ∃ F : E →ₗ[ℂ] E, (∀ u, F (A u) = B u) ∧ (∀ x, ‖F x‖ ≤ γ * ‖x‖) ∧
      (∀ x, ∃ u, F x = B u) ∧
      (∀ x, (∀ u, inner ℂ (A u) x = 0) → F x = 0) := by
  let P := A.range.orthogonalProjectionOnto.toLinearMap
  have hsurj : A.rangeRestrict.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, u, rfl⟩
    exact ⟨u, rfl⟩
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict hsurj
  let G := R ∘ₗ P
  have hG (x : E) : A (G x) = A.range.starProjection x := by
    change (A.rangeRestrict (R (P x))).val = (P x).val
    exact congrArg Subtype.val (LinearMap.congr_fun hR (P x))
  refine ⟨B ∘ₗ G, ?_, ?_, fun x => ⟨G x, rfl⟩, ?_⟩
  · intro u
    have hA : A (G (A u) - u) = 0 := by
      rw [map_sub, hG, Submodule.starProjection_eq_self_iff.mpr (show A u ∈ A.range from ⟨u,rfl⟩),
          sub_self]
    have hB := h (G (A u) - u)
    rw [hA, norm_zero, mul_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at hB
    exact hB
  · intro x
    exact (h (G x)).trans (mul_le_mul_of_nonneg_left
      (by rw [hG]; exact A.range.norm_starProjection_apply_le x) hγ)
  · intro x hx
    have hproj : A.range.starProjection x = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff]
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨u,rfl⟩
      exact hx u
    have hB := h (G x)
    rw [hG, hproj, norm_zero, mul_zero, norm_le_zero_iff] at hB
    exact hB

theorem adjoint_norm_le (T : E →ₗ[ℂ] E) {γ : ℝ}
    (hT : ∀ x, ‖T x‖ ≤ γ * ‖x‖) (y : E) :
    ‖adjoint T y‖ ≤ γ * ‖y‖ := by
  by_cases hz : adjoint T y = 0
  · rw [hz, norm_zero]
    exact (norm_nonneg _).trans (hT y)
  have hp := norm_pos_iff.mpr hz
  apply le_of_mul_le_mul_right _ hp
  calc
    ‖adjoint T y‖ * ‖adjoint T y‖ = ‖inner ℂ (adjoint T y) (adjoint T y)‖ := by
      rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm]
    _ = ‖inner ℂ y (T (adjoint T y))‖ := by rw [adjoint_inner_left]
    _ ≤ ‖y‖ * ‖T (adjoint T y)‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (γ * ‖adjoint T y‖) := mul_le_mul_of_nonneg_left (hT _) (norm_nonneg y)
    _ = γ * ‖y‖ * ‖adjoint T y‖ := by ring

/-- An exact defect factor, even for a map attaining its norm. -/
theorem defectFactor (T : E →ₗ[ℂ] E) (γ : ℝ)
    (hT : ∀ x, ‖T x‖ ≤ γ * ‖x‖) :
    ∃ Z : E →ₗ[ℂ] E, ∀ x, ‖T x‖ ^ 2 + ‖Z x‖ ^ 2 = (γ * ‖x‖) ^ 2 := by
  let h := isSymmetric_adjoint_comp_self T
  let n := Module.finrank ℂ E
  let b := h.eigenvectorBasis (show Module.finrank ℂ E = n from rfl)
  let evs := h.eigenvalues (show Module.finrank ℂ E = n from rfl)
  have heig (i : Fin n) : adjoint T (T (b i)) = (evs i : ℂ) • b i :=
    h.apply_eigenvectorBasis rfl i
  have hev (i : Fin n) : evs i ≤ γ ^ 2 := by
    have hi : ‖T (b i)‖ ^ 2 = evs i := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← adjoint_inner_right, heig, inner_smul_right, b.inner_eq_one,
          mul_one]
      rfl
    have hγi := hT (b i)
    rw [b.norm_eq_one, mul_one] at hγi
    exact hi ▸ pow_le_pow_left₀ (norm_nonneg _) hγi 2
  let t (i : Fin n) := Real.sqrt (γ ^ 2 - evs i)
  have ht (i : Fin n) : (t i : ℂ) ^ 2 = (γ : ℂ) ^ 2 - (evs i : ℂ) := by
    have hi := Real.sq_sqrt (sub_nonneg.mpr (hev i))
    exact_mod_cast hi
  let Z : E →ₗ[ℂ] E := {
    toFun := fun x => ∑ i, ((t i : ℂ) * inner ℂ (b i) x) • b i
    map_add' := by
      intro x y
      simp [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
    map_smul' := by
      intro k x
      simp [inner_smul_right, Finset.smul_sum, smul_smul, mul_left_comm k] }
  have hZ (x : E) (i : Fin n) :
      inner ℂ (b i) (Z x) = (t i : ℂ) * inner ℂ (b i) x := by
    simp [Z, inner_sum, inner_smul_right, b.inner_eq_ite]
  refine ⟨Z, fun x => ?_⟩
  have hsum : inner ℂ (T x) (T x) + inner ℂ (Z x) (Z x) =
      (γ : ℂ)^2 * inner ℂ x x := by
    rw [← adjoint_inner_right, ← b.sum_inner_mul_inner x (adjoint T (T x)),
        ← b.sum_inner_mul_inner (Z x) (Z x), ← b.sum_inner_mul_inner x x,
        ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : inner ℂ (b i) (adjoint T (T x)) =
        (evs i : ℂ) * inner ℂ (b i) x := by
      rw [adjoint_inner_right, ← adjoint_inner_left T x (T (b i)), heig, inner_smul_left,
          Complex.conj_ofReal]
    have e2 : inner ℂ (Z x) (b i) = (t i : ℂ) * inner ℂ x (b i) := by
      rw [← inner_conj_symm, hZ, map_mul, Complex.conj_ofReal, inner_conj_symm]
    rw [e1, e2, hZ]
    linear_combination (inner ℂ x (b i) * inner ℂ (b i) x) * ht i
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at hsum
  rw [mul_pow]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_pow, Complex.ofReal_pow]
  exact hsum

end Light
end
end LightDouglas

/-! ## 3. LightCompletion -/
section LightCompletion
/-!
# B4: scaled two-sided Hilbert-space contraction completion

This proof does not take an inverse of the defect or of a Gram matrix.
Both maps on subspaces extend by zero. In particular the compatibility
condition and norm comparisons suffice even for dependent or empty lists.
-/
noncomputable section
open LinearMap
namespace Light

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Operator form of the completion, including γ = 0. -/
theorem completionMaps {U V : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (A B : U →ₗ[ℂ] E) (C D : V →ₗ[ℂ] E) (γ : ℝ)
    (hγ : 0 ≤ γ) (hab : ∀ u, ‖B u‖ ≤ γ * ‖A u‖)
    (hdc : ∀ v, ‖C v‖ ≤ γ * ‖D v‖)
    (hac : ∀ u v, inner ℂ (A u) (C v) = inner ℂ (B u) (D v)) :
    ∃ W : E →ₗ[ℂ] E, (∀ u, W (A u) = B u) ∧
      (∀ v, adjoint W (D v) = C v) ∧ ∀ x, ‖W x‖ ≤ γ * ‖x‖ := by
  obtain ⟨F, hFA, hF, _, hFzero⟩ := boundedExtension A B γ hγ hab
  obtain ⟨Z, hZ⟩ := defectFactor (adjoint F) γ (adjoint_norm_le F hF)
  let R := C - (adjoint F ∘ₗ D)
  have hR (v : V) : R v = C v - adjoint F (D v) := rfl
  have hAR (u : U) (v : V) : inner ℂ (A u) (R v) = 0 := by
    rw [hR, inner_sub_right, adjoint_inner_right, hFA, hac, sub_self]
  have hFR (v : V) : F (R v) = 0 := hFzero _ (fun u => hAR u v)
  have hRD (v : V) : ‖C v‖ ^ 2 = ‖adjoint F (D v)‖ ^ 2 + ‖R v‖ ^ 2 := by
    have horth : inner ℂ (adjoint F (D v)) (R v) = 0 := by
      rw [adjoint_inner_left, hFR, inner_zero_right]
    have hu := norm_add_sq (𝕜 := ℂ) (adjoint F (D v)) (R v)
    rw [horth, map_zero, mul_zero, add_zero] at hu
    simpa only [hR, add_sub_cancel] using hu
  have hRle (v : V) : ‖R v‖ ≤ 1 * ‖(Z ∘ₗ D) v‖ := by
    rw [one_mul, comp_apply]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hdc v) 2
    rw [hRD, ← hZ (D v)] at hsq
    exact le_of_sq_le_sq (le_of_add_le_add_left hsq) (norm_nonneg _)
  obtain ⟨K, hKR, hK, hKrange, _⟩ := boundedExtension (Z ∘ₗ D) R 1 zero_le_one hRle
  let T := adjoint F + (K ∘ₗ Z)
  have hTeq (x : E) : T x = adjoint F x + K (Z x) := rfl
  have hTA (u : U) : adjoint T (A u) = B u := by
    apply ext_inner_left ℂ
    intro y
    obtain ⟨v, he⟩ := hKrange (Z y)
    rw [adjoint_inner_right, hTeq, inner_add_left, adjoint_inner_left, hFA, he,
        inner_eq_zero_symm.mpr (hAR u v), add_zero]
  have hTD (v : V) : T (D v) = C v := by
    rw [hTeq, show K (Z (D v)) = R v from hKR v, hR, add_sub_cancel]
  have hT (x : E) : ‖T x‖ ≤ γ * ‖x‖ := by
    obtain ⟨v, he⟩ := hKrange (Z x)
    have horth : inner ℂ (adjoint F x) (K (Z x)) = 0 := by
      rw [adjoint_inner_left, he, hFR, inner_zero_right]
    have hKx := hK (Z x)
    rw [one_mul] at hKx
    apply le_of_sq_le_sq _ (mul_nonneg hγ (norm_nonneg _))
    rw [hTeq, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, ← hZ x]
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hKx 2) _
  exact ⟨adjoint T, hTA, by rw [adjoint_adjoint]; exact hTD, adjoint_norm_le T hT⟩

/-- Two-sided bounded completion of a compatible pair of finite lists. -/
theorem completion {I J : Type*} [Fintype I] [Fintype J]
    (a b : I → E) (c d : J → E) (γ : ℝ) (hγ : 0 < γ)
    (hab : ∀ u : I → ℂ, ‖∑ i, u i • b i‖ ≤ γ * ‖∑ i, u i • a i‖)
    (hdc : ∀ v : J → ℂ, ‖∑ j, v j • c j‖ ≤ γ * ‖∑ j, v j • d j‖)
    (hac : ∀ i j, inner ℂ (a i) (c j) = inner ℂ (b i) (d j)) :
    ∃ W : E →ₗ[ℂ] E, (∀ i, W (a i) = b i) ∧
      (∀ j, adjoint W (d j) = c j) ∧ ∀ x, ‖W x‖ ≤ γ * ‖x‖ := by
  classical
  obtain ⟨W, hW, hW', hbound⟩ := completionMaps
    (Fintype.linearCombination ℂ a) (Fintype.linearCombination ℂ b)
    (Fintype.linearCombination ℂ c) (Fintype.linearCombination ℂ d)
    γ hγ.le hab hdc (by
      intro u v
      simp only [Fintype.linearCombination_apply, sum_inner, inner_smul_left, inner_sum,
        inner_smul_right, hac])
  refine ⟨W, ?_, ?_, hbound⟩
  · intro i
    simpa [Fintype.linearCombination_apply, Pi.single_apply, ite_smul] using
      hW (Pi.single i (1 : ℂ))
  · intro j
    simpa [Fintype.linearCombination_apply, Pi.single_apply, ite_smul] using
      hW' (Pi.single j (1 : ℂ))

end Light
end
end LightCompletion

/-! ## 4. LightSplit -/
section LightSplit
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Game

theorem sum_gap (x y : I → E) (h : Diag x y) (u : I → ℂ) :
    ‖∑ i, u i • x i‖^2 - ‖∑ i, u i • y i‖^2 = ∑ i, ‖u i‖^2 * difference x y i := by
  classical
  have g (v : E) : ‖v‖^2 = (inner ℂ v v).re := norm_sq_eq_re_inner (𝕜 := ℂ) v
  rw [g,g,sum_inner,sum_inner,Complex.re_sum,Complex.re_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, inner_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← g,← g,norm_smul,norm_smul]
    unfold difference
    ring
  · intro j _ ne
    simp only [inner_smul_left, inner_smul_right,h i j (Ne.symm ne),sub_self]

theorem sum_cs (x : I → E) (u : I → ℂ) :
    ‖∑ i, u i • x i‖^2 ≤ (∑ i, ‖u i‖^2)*mass x := by
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
  simp_rw [norm_smul]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem cmp (x y : I → E) (h : Diag x y) (γ : ℝ) (hp : 0 < γ)
    (h1 : γ ≤ 1) (g : ∀ i, (1-γ^2)*mass x ≤ difference x y i) (u : I → ℂ) :
    ‖∑ i, u i • y i‖ ≤ γ * ‖∑ i, u i • x i‖ := by
  have d : (1-γ^2)*‖∑ i, u i • x i‖^2 ≤ ∑ i, ‖u i‖^2 * difference x y i := by
    apply le_trans (mul_le_mul_of_nonneg_left (sum_cs x u) (by nlinarith : 0 ≤ 1-γ^2))
    rw [mul_left_comm, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (g i) (sq_nonneg _)
  rw [← sum_gap _ _ h] at d
  exact le_of_sq_le_sq (by nlinarith) (by positivity)
omit [InnerProductSpace ℂ E] in
theorem two_radius (x y : B → E) (h : mass x = mass y)
    (dim : Fintype.card B ≤ 2) (i : B) : |difference x y i| = radius x y := by
  classical
  let s := (Finset.univ : Finset B).erase i
  have hs : s.card ≤ 1 := by
    unfold s
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  have t : ∑ j ∈ s, |difference x y j| = |∑ j ∈ s, difference x y j| := by
    rcases s.eq_empty_or_nonempty with he|⟨k,hk⟩
    · simp [he]
    · rw [Finset.sum_eq_single_of_mem k hk,Finset.sum_eq_single_of_mem k hk]
      all_goals intro l hl ne; exact (ne (Finset.card_le_one.mp hs l hl k hk)).elim
  have hsum : ∑ j, difference x y j = 0 := by
    simp only [difference, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  unfold s at t
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    hsum, zero_sub, abs_neg] at t
  unfold radius
  linarith

omit [InnerProductSpace ℂ E] in
theorem submass (x : B → E) (p : B → Prop) [DecidablePred p] :
    mass (fun i : Subtype p => x i) ≤ mass x := by
  unfold mass
  have a : ∑ i : Subtype p, ‖x i.val‖^2 = ∑ i ∈ Finset.univ.filter p, ‖x i‖^2 :=
    (Finset.sum_subtype _ (by simp) (fun i => ‖x i‖^2)).symm
  rw [a]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
/-- Interpolate in opposite directions on the two signs of the vacuum block. -/
theorem interpolate [FiniteDimensional ℂ E] {x y : B → E} (hd : Diag x y)
    {ℓ γ : ℝ} (hx : mass x = ℓ) (hy : mass y = ℓ)
    (hp : 0 < γ) (h1 : γ ≤ 1) (gap : ∀ i, (1-γ^2)*ℓ ≤ |difference x y i|) :
    ∃ W : E →ₗ[ℂ] E,
      (∀ i, 0 ≤ difference x y i → W (x i) = y i) ∧
      (∀ i, difference x y i < 0 → adjoint W (y i) = x i) ∧
      ∀ u, ‖W u‖ ≤ γ*‖u‖ := by
  classical
  let p (i : B) := 0 ≤ difference x y i
  let m (i : B) := difference x y i < 0
  let a (i : Subtype p) := x i
  let b (i : Subtype p) := y i
  let c (i : Subtype m) := x i
  let d (i : Subtype m) := y i
  have z : 0 ≤ 1-γ^2 := by nlinarith
  have p1 (i : Subtype p) : (1-γ^2)*mass a ≤ difference a b i := by
    have t := gap i
    rw [abs_of_nonneg (show 0 ≤ difference x y i from i.property)] at t
    exact (mul_le_mul_of_nonneg_left ((submass x p).trans hx.le) z).trans t
  have p2 (i : Subtype m) : (1-γ^2)*mass d ≤ difference d c i := by
    have t := gap i
    rw [abs_of_neg (show difference x y i < 0 from i.property)] at t
    have h : difference d c i = -difference x y i := by
      unfold difference d c
      ring
    rw [h]
    exact (mul_le_mul_of_nonneg_left ((submass y m).trans hy.le) z).trans t
  obtain ⟨W,pos,neg,hW⟩ := completion a b c d γ hp
    (cmp a b (fun i j h => hd i j (fun he => h (Subtype.ext he))) γ hp h1 p1)
    (cmp d c (fun i j h => (hd i j (fun he => h (Subtype.ext he))).symm) γ hp h1 p2)
    (fun i j => hd i j (by
      intro hs
      have ni : 0 ≤ difference x y i := i.property
      rw [hs] at ni
      exact (not_lt.mpr ni) j.property))
  exact ⟨W, fun i hi => pos ⟨i,hi⟩, fun i hi => neg ⟨i,hi⟩, hW⟩
end Game
end
end Light
end LightSplit

/-! ## 5. LightDual -/
section LightDual
/-! A common quadratic certificate for both signs, avoiding singular-value
decompositions, limits and the choice of a basis on the discarded system. -/
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [FiniteDimensional ℂ E]
open scoped InnerProductSpace
local notation "ip" => inner ℂ


structure Resolvent (A L : E →ₗ[ℂ] E) : Prop where
  solve : ∀ t, L t - A (adjoint A (L t)) = t

theorem get_resolvent (A : E →ₗ[ℂ] E) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (ha : ∀ x, ‖A x‖ ≤ q*‖x‖) : ∃ L, Resolvent A L := by
  let T := LinearMap.id (R := ℂ) (M := E) - A.comp (adjoint A)
  have hi : Function.Injective T := by
    refine (injective_iff_map_eq_zero _).2 ?_
    intro x hx
    change x - A (adjoint A x) = 0 at hx
    by_contra hn
    have a := (ha (adjoint A x)).trans (mul_le_mul_of_nonneg_left
      (adjoint_norm_le A ha x) hq)
    rw [← sub_eq_zero.mp hx] at a
    have b : q * q < 1 := by nlinarith
    exact (not_lt.mpr a) (by nlinarith [mul_lt_mul_of_pos_right b (norm_pos_iff.mpr hn)])
  let F := LinearEquiv.ofBijective T ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨F.symm.toLinearMap, ⟨fun t => F.apply_symm_apply t⟩⟩

/-- A simple resolvent estimate on a single residual. -/
theorem residual {A : E →ₗ[ℂ] E} {q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (ha : ∀ x, ‖A x‖ ≤ q*‖x‖)
    (u v : E) (eq : u - A (adjoint A u) = v) :
    0 ≤ (ip u v).re ∧ (1-q^2) * (ip u v).re ≤ ‖v‖^2 := by
  have H : (ip u v).re = ‖u‖^2 - ‖adjoint A u‖^2 := by
    rw [← eq, inner_sub_right, ← adjoint_inner_left, Complex.sub_re]
    exact congrArg₂ (· - ·) (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have t := pow_le_pow_left₀ (norm_nonneg _) (adjoint_norm_le A ha u) 2
  have bound : (1-q^2)*‖u‖^2 ≤ (ip u v).re := by rw [H]; nlinarith
  have pos : 0 < 1-q^2 := by nlinarith
  have cs : (ip u v).re ≤ ‖u‖*‖v‖ := re_inner_le_norm (𝕜 := ℂ) u v
  refine ⟨(mul_nonneg pos.le (sq_nonneg _)).trans bound, ?_⟩
  have hm : (1-q^2)*‖u‖ ≤ ‖v‖ := by
    by_cases hu : u = 0
    · simp [hu]
    exact le_of_mul_le_mul_right (by nlinarith) (norm_pos_iff.mpr hu)
  nlinarith [mul_le_mul_of_nonneg_right hm (norm_nonneg v), mul_le_mul_of_nonneg_left cs pos.le]

def fee (A L : E →ₗ[ℂ] E) (x y : E) : ℝ :=
  ‖x‖^2 - ‖y‖^2 + 2*(ip (L (y - A x)) (y - A x)).re

theorem fee_both (A L : E →ₗ[ℂ] E) (hl : Resolvent A L) (x y : E) :
    ∃ v, v - adjoint A (adjoint (adjoint A) v) = x - adjoint A y ∧
    fee A L x y = ‖y‖^2 - ‖x‖^2 + 2*(ip v (x - adjoint A y)).re := by
  let u := L (y - A x)
  let v := x - adjoint A u
  have hv : y - A v = u := by
    have t : u - A (adjoint A u) = y - A x := hl.solve _
    unfold v
    rw [map_sub, show y - (A x - A (adjoint A u)) = y - A x + A (adjoint A u) by abel, ← t, sub_add_cancel]
  refine ⟨v, ?_, ?_⟩
  · rw [adjoint_adjoint]
    conv_rhs => rw [show y = u + A v by rw [← hv, sub_add_cancel], map_add, ← sub_sub]
  · change ‖x‖^2 - ‖y‖^2 + 2 * (ip u (y - A x)).re = _
    have ux : (ip u (A x)).re = ‖x‖^2 - (ip v x).re := by
      rw [← adjoint_inner_left, show adjoint A u = x - v from (sub_sub_cancel x _).symm,
        inner_sub_left, Complex.sub_re]
      exact congrArg (· - (ip v x).re) (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    have vy : (ip v (adjoint A y)).re = ‖y‖^2 - (ip u y).re := by
      rw [adjoint_inner_right, show A v = y - u by rw [← hv, sub_sub_cancel], inner_sub_left,
        Complex.sub_re]
      exact congrArg (· - (ip u y).re) (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
    rw [inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re]
    linarith
structure FeeBounds (A L : E →ₗ[ℂ] E) (q : ℝ) : Prop where
  pos : ∀ x y, ‖x‖^2 - ‖y‖^2 ≤ fee A L x y
  neg : ∀ x y, ‖y‖^2 - ‖x‖^2 ≤ fee A L x y
  ub : ∀ x y, (1-q^2)*(fee A L x y - (‖x‖^2-‖y‖^2)) ≤ 2*‖y-A x‖^2
  ub' : ∀ x y, (1-q^2)*(fee A L x y - (‖y‖^2-‖x‖^2)) ≤ 2*‖x-adjoint A y‖^2

theorem get_fee (A : E →ₗ[ℂ] E) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (ha : ∀ x, ‖A x‖ ≤ q*‖x‖) : ∃ L, FeeBounds A L q := by
  obtain ⟨L,hL⟩ := get_resolvent A hq hq1 ha
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold fee
    linarith [(residual hq hq1 ha _ _ (hL.solve (y - A x))).1]
  · intro x y
    obtain ⟨v,ev,hv⟩ := fee_both A L hL x y
    rw [hv]
    linarith [(residual hq hq1 (adjoint_norm_le A ha) _ _ ev).1]
  · intro x y
    unfold fee
    linarith [(residual hq hq1 ha _ _ (hL.solve (y - A x))).2]
  · intro x y
    obtain ⟨v,ev,hv⟩ := fee_both A L hL x y
    rw [hv]
    linarith [(residual hq hq1 (adjoint_norm_le A ha) _ _ ev).2]

theorem fee_exc (A L : E →ₗ[ℂ] E) {q : ℝ} (_hq : 0 ≤ q)
    (ha : ∀ x, ‖A x‖ ≤ q*‖x‖) (h : FeeBounds A L q) (x y : E) :
    (1-q^2)*fee A L x y ≤ (1+q^2)*(‖x‖^2+‖y‖^2) + 4*q*(‖x‖*‖y‖) := by
  have a := h.ub x y
  rw [norm_sub_sq (𝕜 := ℂ)] at a
  have hcs := re_inner_le_norm (𝕜 := ℂ) (-y) (A x)
  rw [inner_neg_left, map_neg, norm_neg] at hcs
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (ha x) 2, mul_le_mul_of_nonneg_left (ha x) (norm_nonneg y)]

end
end Light
end LightDual

/-! ## 6. LightTransfer -/
section LightTransfer
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [FiniteDimensional ℂ E]

def bill (A L : E →ₗ[ℂ] E) (x y : I → E) := ∑ i, fee A L (x i) (y i)

theorem bill_eq (A L : E →ₗ[ℂ] E) (x y : I → E) :
    bill A L x y = mass x - mass y +
     2*((corr y y (adjoint L)).re - (corr y x ((adjoint L).comp A)).re -
     ((corr x y (adjoint (L.comp A))).re -
     (corr x x ((adjoint (L.comp A)).comp A)).re)) := by
  simp only [bill, mass, corr, Complex.re_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fee, map_sub, comp_apply, adjoint_inner_right, inner_sub_left, inner_sub_right,
    Complex.sub_re]
  ring

theorem Readout.equal {x y : I → E} {u v : J → E}
    (h : Readout x y u v) (A L : E →ₗ[ℂ] E) :
    bill A L x y = bill A L u v := by
  rw [bill_eq, bill_eq, h.xx.mass_eq, h.yy.mass_eq, h.yy, h.yx, h.xy, h.xx]

omit [FiniteDimensional ℂ E] in
@[simp] theorem bill_join (A L : E →ₗ[ℂ] E) (x y : I → E) (a b : J → E) :
    bill A L (joinR x a) (joinR y b) = bill A L x y + bill A L a b := by
  simp [bill, joinR, Fintype.sum_sum_type]

theorem Game.Valid.dual {g : Game B S O P E} {e : ℝ} (h : g.Valid e)
    {A L : E →ₗ[ℂ] E} {q : ℝ} (H : FeeBounds A L q) :
    2*g.distance ≤ bill A L g.x g.y + bill A L g.a g.b := by
  have eq := h.out.equal A L
  simp only [Game.left, Game.right, Game.posOut, Game.negOut, bill_join] at eq
  have l : mass g.u - mass g.v ≤ bill A L g.u g.v := by
    unfold mass bill
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => H.pos _ _
  have r : mass g.z - mass g.w ≤ bill A L g.w g.z := by
    unfold mass bill
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => H.neg _ _
  unfold Game.distance
  linarith [h.ox,h.oy]

theorem bill_exc (A L : E →ₗ[ℂ] E) {q : ℝ} (hq : 0 ≤ q)
    (ha : ∀ x, ‖A x‖ ≤ q*‖x‖) (h : FeeBounds A L q) (x y : I → E) :
    (1-q^2)*bill A L x y ≤ (1+q^2)*(mass x+mass y) + 4*q*(∑ i, ‖x i‖*‖y i‖) := by
  simp only [bill, mass, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => fee_exc A L hq ha h _ _
end
end Light
end LightTransfer

/-! ## 7. LightExcited -/
section LightExcited
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Game

omit [InnerProductSpace ℂ E] in
theorem abs_sq_cs (x y : I → E) :
    (∑ i, |‖x i‖^2 - ‖y i‖^2|)^2 ≤ (mass x + mass y)^2 -
      4*(∑ i, ‖x i‖ * ‖y i‖)^2 := by
  let a (i : I) := |‖x i‖-‖y i‖|
  let b (i : I) := ‖x i‖+‖y i‖
  have ab : ∀ i, |‖x i‖^2 - ‖y i‖^2| = a i*b i := by
    intro i
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),mul_comm]
  have aa : ∑ i, a i^2 = mass x + mass y - 2*∑ i, ‖x i‖ * ‖y i‖ := by
    simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [a]
    rw [sq_abs]
    ring
  have bb : ∑ i, b i^2 = mass x + mass y + 2*∑ i, ‖x i‖ * ‖y i‖ := by
    simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [b]
    ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  rw [aa,bb] at h
  simp_rw [ab]
  linarith

theorem inner_sq_re (v : E) : (inner ℂ v v).re = ‖v‖^2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm

theorem Valid.info {g : Game B S O P E} {e : ℝ} (h : g.Valid e)
    (ha : mass g.a = e) (hb : mass g.b = e) :
    0 ≤ radius g.x g.y ∧ radius g.x g.y ≤ e ∧
    ∑ i, ‖g.a i‖*‖g.b i‖ ≤ Real.sqrt (e^2 - (radius g.x g.y)^2) := by
  have hl : 0 ≤ radius g.x g.y := by unfold radius; positivity
  have hu : 2*radius g.x g.y ≤ ∑ i, |‖g.a i‖^2 - ‖g.b i‖^2| := by
    unfold radius
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Fintype.sum_prod_type, Finset.sum_comm (s := (Finset.univ : Finset S))]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := congrArg Complex.re (h.common i i)
    simp only [marginal, Complex.add_re,Complex.re_sum,inner_sq_re] at hi
    have t : difference g.x g.y i = -(∑ s, (‖g.a (s,i)‖^2 - ‖g.b (s,i)‖^2)) := by
      unfold difference
      rw [Finset.sum_sub_distrib]
      linarith
    rw [t, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hh := abs_sq_cs g.a g.b
  rw [ha,hb] at hh
  have hh' := (pow_le_pow_left₀ (by positivity) hu 2).trans hh
  have he : 0 ≤ e := ha ▸ mass_ge g.a
  exact ⟨hl, by nlinarith [sq_nonneg (∑ i, ‖g.a i‖ * ‖g.b i‖)], Real.le_sqrt_of_sq_le (by nlinarith)⟩
end Game
end
end Light
end LightExcited

/-! ## 8. LightVacuum -/
section LightVacuum
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [FiniteDimensional ℂ E]
namespace Game

theorem fee_vac {A L : E →ₗ[ℂ] E} {q t : ℝ} (F : FeeBounds A L q)
    (x y : E) (hp : 0 ≤ ‖x‖^2 - ‖y‖^2 → A x = (t:ℂ) • y)
    (hn : ‖x‖^2 - ‖y‖^2 < 0 → adjoint A y = (t:ℂ) • x) :
    (1-q^2)*fee A L x y ≤ (1-q^2)*|‖x‖^2 - ‖y‖^2| +
      (1-t)^2*((‖x‖^2+‖y‖^2) - |‖x‖^2 - ‖y‖^2|) := by
  have g (v : E) : ‖v - (t:ℂ) • v‖^2 = (1-t)^2 * ‖v‖^2 := by
    rw [show v - (t:ℂ) • v = ((1-t:ℝ):ℂ) • v by rw [Complex.ofReal_sub,
      Complex.ofReal_one, sub_smul, one_smul], norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  rcases le_or_gt 0 (‖x‖^2 - ‖y‖^2) with p|n
  · have h := F.ub x y
    rw [hp p, g] at h
    rw [abs_of_nonneg p]
    linarith
  · have h := F.ub' x y
    rw [hn n, g] at h
    rw [abs_of_neg n]
    linarith

theorem bill_vac {A L : E →ₗ[ℂ] E} {q t : ℝ} (F : FeeBounds A L q)
    (x y : B → E) (hp : ∀ i, 0 ≤ difference x y i → A (x i) = (t:ℂ) • y i)
    (hn : ∀ i, difference x y i < 0 → adjoint A (y i) = (t:ℂ) • x i) :
    (1-q^2)*bill A L x y ≤ (1-q^2)*(2*radius x y) +
      (1-t)^2*((mass x + mass y) - 2*radius x y) := by
  rw [show 2*radius x y = ∑ i, |difference x y i| by unfold radius; ring]
  simp only [mass, bill, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => fee_vac F _ _ (hp i) (hn i)
/-- The common estimate for arbitrary dimensions and two prior levels. -/
theorem Valid.rational {g : Game B S O P E} {e : ℝ}
    (h : g.Valid e) (ha : mass g.a = e) (hb : mass g.b = e)
    (hd : Diag g.x g.y) {γ : ℝ} (hp : 0 < γ) (h1 : γ ≤ 1)
    (gap : ∀ i, (1-γ^2)*(1-e) ≤ |difference g.x g.y i|)
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    (1-q^2)*g.distance ≤ (1-q^2)*radius g.x g.y +
    (1-q/γ)^2*(1-e-radius g.x g.y) + (1+q^2)*e +
      2*q*Real.sqrt (e^2-(radius g.x g.y)^2) := by
  have hx : mass g.x = 1-e := by linarith [h.nx]
  have hy : mass g.y = 1-e := by linarith [h.ny]
  obtain ⟨W,pos,neg,w⟩ := interpolate hd hx hy hp h1 gap
  let t := q/γ
  let A := (t:ℂ) • W
  have a (u : E) : ‖A u‖ ≤ q*‖u‖ := by
    have ht : 0 ≤ t := div_nonneg hq hp.le
    simp only [A, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    apply le_trans (mul_le_mul_of_nonneg_left (w u) ht)
    rw [← mul_assoc, show t*γ = q from div_mul_cancel₀ _ hp.ne']
  obtain ⟨L,F⟩ := get_fee A hq hq1 a
  have p (i) (hi : 0 ≤ difference g.x g.y i) : A (g.x i) = (t:ℂ) • g.y i := by
    rw [show A = (t:ℂ) • W from rfl, LinearMap.smul_apply, pos i hi]
  have n (i) (hi : difference g.x g.y i < 0) : adjoint A (g.y i) = (t:ℂ) • g.x i := by
    unfold A
    rw [map_smulₛₗ, LinearMap.smul_apply, neg i hi]
    simp
  have b := bill_vac F _ _ p n
  rw [hx,hy] at b
  have c := bill_exc A L hq a F g.a g.b
  rw [ha,hb] at c
  have s := mul_le_mul_of_nonneg_left (h.info ha hb).2.2 hq
  have d := mul_le_mul_of_nonneg_left (h.dual F) (show 0 ≤ 1-q^2 by nlinarith)
  dsimp [t] at b
  linarith only [s,b,c,d]
end Game
end
end Light
end LightVacuum

/-! ## 9. LightRotate -/
section LightRotate
/-!
# Diagonalising the vacuum difference

A single change of basis on the receiver is performed simultaneously in
both input vectors and every excited mode. By cyclicity of matrix trace the
same readout still works on the transformed input, with unchanged scores.
-/

namespace Light.Game
noncomputable section
open Matrix
variable {B S O P E : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Change the receiver basis for a single signal level. -/
def changeBasis (Q : Matrix B B ℂ) (x : B → E) (j : B) : E :=
  ∑ k, Q k j • x k

def changeExcited (Q : Matrix B B ℂ) (a : S × B → E) (p : S × B) : E :=
  changeBasis Q (fun i => a (p.1,i)) p.2

def Lgram (x y : B → E) (L : E →ₗ[ℂ] E) : Matrix B B ℂ :=
  Matrix.of fun i j => inner ℂ (x i) (L (y j))

omit [Fintype B] in
theorem Lgram_hermitian (x : B → E) :
    (Lgram x x LinearMap.id).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  exact inner_conj_symm _ _

theorem Lgram_change (Q : Matrix B B ℂ) (x y : B → E) (L : E →ₗ[ℂ] E) :
    Lgram (changeBasis Q x) (changeBasis Q y) L = star Q * Lgram x y L * Q := by
  ext i j
  rw [Matrix.mul_assoc]
  simp only [Lgram, Matrix.of_apply, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, changeBasis, map_sum, map_smul, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Finset.mul_sum, Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
  ring

theorem corr_changeBasis [DecidableEq B] (Q : Matrix.unitaryGroup B ℂ)
    (x y : B → E) (L : E →ₗ[ℂ] E) :
    corr (changeBasis Q x) (changeBasis Q y) L = corr x y L := by
  change Matrix.trace (Lgram _ _ _) = Matrix.trace (Lgram x y L)
  rw [Lgram_change, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Q.2.2, one_mul]

theorem corr_changeExcited [DecidableEq B] (Q : Matrix.unitaryGroup B ℂ)
    (a b : S × B → E) (L : E →ₗ[ℂ] E) :
    corr (changeExcited Q a) (changeExcited Q b) L = corr a b L := by
  unfold corr
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ =>
    corr_changeBasis Q (fun i => a (s,i)) (fun i => b (s,i)) L

def marginalMat (x : B → E) (a : S × B → E) : Matrix B B ℂ :=
  Lgram x x LinearMap.id + ∑ s : S,
    Lgram (fun i => a (s,i)) (fun i => a (s,i)) LinearMap.id

omit [Fintype B] in
theorem marginalMat_apply (x : B → E) (a : S × B → E) (i j : B) :
    marginalMat x a i j = marginal x a i j := by
  simp only [marginalMat, Matrix.add_apply, Matrix.sum_apply, Lgram, Matrix.of_apply,
    LinearMap.id_apply, marginal]

theorem marginalMat_change (Q : Matrix B B ℂ) (x : B → E) (a : S × B → E) :
    marginalMat (changeBasis Q x) (changeExcited Q a) = star Q * marginalMat x a * Q := by
  simp only [marginalMat, changeExcited, Lgram_change, mul_add, add_mul,
    Finset.mul_sum, Finset.sum_mul]

theorem Lgram_diagonal [DecidableEq B] (x y : B → E) :
    ∃ Q : Matrix.unitaryGroup B ℂ, Diag (changeBasis Q x) (changeBasis Q y) := by
  have h := (Lgram_hermitian x).sub (Lgram_hermitian y)
  refine ⟨h.eigenvectorUnitary, fun i j hij => ?_⟩
  apply sub_eq_zero.mp
  change (Lgram (changeBasis h.eigenvectorUnitary x) (changeBasis h.eigenvectorUnitary x)
    LinearMap.id - Lgram (changeBasis h.eigenvectorUnitary y) (changeBasis h.eigenvectorUnitary y)
    LinearMap.id) i j = 0
  rw [Lgram_change, Lgram_change, ← sub_mul, ← mul_sub]
  have hu := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hu
  rw [hu, diagonal_apply_ne _ hij]

theorem rebase {g : Game B S O P E} {e : ℝ} (h : g.Valid e) [DecidableEq B]
    (Q : Matrix.unitaryGroup B ℂ) :
    (Game.mk (changeBasis Q g.x) (changeBasis Q g.y) (changeExcited Q g.a)
      (changeExcited Q g.b) g.u g.v g.w g.z).Valid e ∧
    mass (changeExcited Q g.a) = mass g.a ∧ mass (changeExcited Q g.b) = mass g.b := by
  let f : Game B S O P E :=
    {g with x := changeBasis Q g.x, y := changeBasis Q g.y,
            a := changeExcited Q g.a, b := changeExcited Q g.b}
  have hxa : mass f.x = mass g.x := Same.mass_eq (corr_changeBasis Q _ _)
  have hya : mass f.y = mass g.y := Same.mass_eq (corr_changeBasis Q _ _)
  have haa : mass f.a = mass g.a := Same.mass_eq (corr_changeExcited Q _ _)
  have hba : mass f.b = mass g.b := Same.mass_eq (corr_changeExcited Q _ _)
  refine ⟨?_, haa, hba⟩
  change f.Valid e
  refine ⟨by rw [hxa, haa, h.nx], by rw [hya, hba, h.ny],
    haa.le.trans h.ax, hba.le.trans h.ay, ?_, ?_⟩
  · have hm : marginalMat g.x g.a = marginalMat g.y g.b := by
      ext i j
      rw [marginalMat_apply, marginalMat_apply, h.common]
    intro i j
    rw [← marginalMat_apply, ← marginalMat_apply]
    dsimp only [f]
    rw [marginalMat_change, marginalMat_change, hm]
  · have aux (x y : B → E) (a b : S × B → E) (L : E →ₗ[ℂ] E) :
        corr (joinR (changeBasis Q x) (changeExcited Q a))
          (joinR (changeBasis Q y) (changeExcited Q b)) L =
        corr (joinR x a) (joinR y b) L := by
      rw [corr_join, corr_join, corr_changeBasis, corr_changeExcited]
    exact ⟨fun L => (aux g.x g.x g.a g.a L).trans (h.out.xx L),
      fun L => (aux g.y g.y g.b g.b L).trans (h.out.yy L),
      fun L => (aux g.x g.y g.a g.b L).trans (h.out.xy L),
      fun L => (aux g.y g.x g.b g.a L).trans (h.out.yx L)⟩

/-- Without loss of generality for any binary score the vacuum difference
is diagonal in the receiver index. All four common-readout identities and
the input-dependent energy costs are preserved. -/
theorem Valid.rotate {g : Game B S O P E} {e : ℝ} (h : g.Valid e) :
    ∃ f : Game B S O P E, f.Valid e ∧ f.distance = g.distance ∧
      mass f.a = mass g.a ∧ mass f.b = mass g.b ∧ Diag f.x f.y := by
  classical
  obtain ⟨Q,hQ⟩ := Lgram_diagonal g.x g.y
  obtain ⟨ok,ha,hb⟩ := rebase h Q
  exact ⟨_,ok,rfl,ha,hb,hQ⟩

end
end Light.Game
end LightRotate

/-! ## 10. LightPad -/
section LightPad
/-!
# Equalising per-message costs

A sender may append a two-level system in a message-dependent pure state.
Its excited copy of the whole signal, including the old vacuum, counts as
nonvacuum. The receiver need not use this extra system. This is a relaxation
for a converse, preserving the receiver dimension and the binary score.
-/
namespace Light.Game
noncomputable section
variable {B S O P E I : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Padding

omit [InnerProductSpace ℂ E] in
theorem coefficients (x : B → E) (a : S × B → E) (e : ℝ)
    (he : e < 1) (hn : mass x + mass a = 1) (ha : mass a ≤ e) :
    ∃ c s : ℝ, c^2 + s^2 = 1 ∧ c^2 * mass x = 1 - e := by
  have hx : 0 < mass x := by linarith
  let w := (1 - e) / mass x
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr he.le) hx.le
  have hw' : w ≤ 1 := (div_le_one hx).mpr (by linarith)
  refine ⟨√w, √(1 - w), ?_, ?_⟩
  · rw [Real.sq_sqrt hw, Real.sq_sqrt (sub_nonneg.mpr hw')]
    ring
  · rw [Real.sq_sqrt hw, div_mul_cancel₀ _ hx.ne']

def scaled (c : ℝ) (x : I → E) (i : I) := (c : ℂ) • x i

def doubled (c s : ℝ) (x : I → E) := joinR (scaled c x) (scaled s x)

def excited (c s : ℝ) (x : B → E) (a : S × B → E)
    (p : (S ⊕ Unit ⊕ S) × B) : E :=
  Sum.elim (fun i => (c : ℂ) • a (i,p.2))
    (Sum.elim (fun _ => (s : ℂ) • x p.2) (fun i => (s : ℂ) • a (i,p.2))) p.1

theorem mass_scaled (c : ℝ) (x : I → E) : mass (scaled c x) = c^2 * mass x := by
  simp only [mass, scaled, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Finset.mul_sum]

theorem mass_doubled {c s : ℝ} (h : c^2 + s^2 = 1) (x : I → E) :
    mass (doubled c s x) = mass x := by
  rw [doubled, mass_join, mass_scaled, mass_scaled, ← add_mul, h, one_mul]

theorem corr_scaled (c d : ℝ) (x y : I → E) (L : E →ₗ[ℂ] E) :
    corr (scaled c x) (scaled d y) L = (c : ℂ) * d * corr x y L := by
  simp only [corr, scaled, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Finset.mul_sum, mul_assoc, mul_left_comm]

theorem corr_doubled (c s d t : ℝ) (x y : I → E) (L : E →ₗ[ℂ] E) :
    corr (doubled c s x) (doubled d t y) L =
      ((c : ℂ) * d + (s : ℂ) * t) * corr x y L := by
  rw [doubled, doubled, corr_join, corr_scaled, corr_scaled, add_mul]

theorem corr_excited (c s d t : ℝ) (x y : B → E) (a b : S × B → E)
    (L : E →ₗ[ℂ] E) : corr (excited c s x a) (excited d t y b) L =
    corr (scaled c a) (scaled d b) L +
    (corr (scaled s x) (scaled t y) L + corr (scaled s a) (scaled t b) L) := by
  simp [corr, excited, scaled, Fintype.sum_prod_type, Fintype.sum_sum_type]

omit [Fintype B] in
theorem marginal_eq {c s : ℝ} (hc : c^2 + s^2 = 1) (x : B → E) (a : S × B → E)
    (i j : B) : marginal (scaled c x) (excited c s x a) i j = marginal x a i j := by
  have h : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast hc
  simp only [marginal, excited, scaled, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_unique, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← Finset.mul_sum]
  linear_combination (inner ℂ (x i) (x j) + ∑ k, inner ℂ (a (k,i)) (a (k,j))) * h

theorem aux {x y : B → E} {a b : S × B → E} {u v : O → E} {w z : P → E}
    (c s d t : ℝ) (h : Same (joinR x a) (joinR y b) (joinR u w) (joinR v z)) :
    Same (joinR (scaled c x) (excited c s x a)) (joinR (scaled d y) (excited d t y b))
      (joinR (doubled c s u) (doubled c s w)) (joinR (doubled d t v) (doubled d t z)) := by
  intro L
  have h' := h L
  rw [corr_join, corr_join] at h'
  rw [corr_join, corr_join, corr_excited, corr_scaled, corr_scaled, corr_scaled, corr_scaled,
      corr_doubled, corr_doubled]
  linear_combination ((c : ℂ) * d + (s : ℂ) * t) * h'

theorem mass_eq {c s e : ℝ} (x : B → E) (a : S × B → E)
    (hc : c^2 + s^2 = 1) (hcx : c^2 * mass x = 1 - e) (hn : mass x + mass a = 1) :
    mass (excited c s x a) = e := by
  have hh : Same (joinR x a) (joinR x a) (joinR x a) (joinR x a) := fun _ => rfl
  have h := (aux c s c s hh).mass_eq
  rw [mass_join, mass_join, mass_doubled hc, mass_doubled hc, mass_scaled, hcx, hn] at h
  linarith

end Padding

open Padding in
/-- Both costs may be made equal to their individual ceiling. -/
theorem Valid.pad {g : Game B S O P E} {e : ℝ} (h : g.Valid e) (he : e < 1) :
    ∃ f : Game B (S ⊕ Unit ⊕ S) (O ⊕ O) (P ⊕ P) E, f.Valid e ∧
      f.distance = g.distance ∧ mass f.a = e ∧ mass f.b = e := by
  obtain ⟨c,s,hc,hcx⟩ := coefficients g.x g.a e he h.nx h.ax
  obtain ⟨d,t,hd,hdy⟩ := coefficients g.y g.b e he h.ny h.ay
  let f : Game B (S ⊕ Unit ⊕ S) (O ⊕ O) (P ⊕ P) E :=
    ⟨scaled c g.x, scaled d g.y, excited c s g.x g.a, excited d t g.y g.b,
      doubled c s g.u, doubled d t g.v, doubled c s g.w, doubled d t g.z⟩
  have ha : mass f.a = e := mass_eq g.x g.a hc hcx h.nx
  have hb : mass f.b = e := mass_eq g.y g.b hd hdy h.ny
  have hdif : f.distance = g.distance := by
    dsimp only [distance, f]
    rw [mass_doubled hc, mass_doubled hd]
  refine ⟨f, ⟨?_, ?_, ha.le, hb.le, ?_, ?_⟩, hdif, ha, hb⟩
  · rw [ha]
    dsimp only [f]
    rw [mass_scaled, hcx, sub_add_cancel]
  · rw [hb]
    dsimp only [f]
    rw [mass_scaled, hdy, sub_add_cancel]
  · intro i j
    dsimp only [f]
    rw [marginal_eq hc, marginal_eq hd, h.common]
  · exact ⟨aux c s c s h.out.xx, aux d t d t h.out.yy, aux c s d t h.out.xy, aux d t c s h.out.yx⟩

end
end Light.Game
end LightPad

/-! ## 11. LightScalarDefs -/
section LightScalarDefs
/-! Sharp candidate curves for the binary discrimination problem. -/
namespace Light
noncomputable section

def threeLimit : ℝ := Real.sqrt 2 - 1
def twoLimit : ℝ := 2*Real.sqrt 3 - 3

def threeAt (e r : ℝ) : ℝ :=
  r + Real.sqrt ((1-r)^2 - (1-e-r-Real.sqrt (e^2-r^2))^2)
def twoAt (e r : ℝ) : ℝ :=
  r/2 + Real.sqrt ((1-r/2)^2 - (Real.sqrt ((1-e)*(1-e-r))-Real.sqrt (e^2-r^2))^2)

theorem threeLimit_bounds : 0 < threeLimit ∧ threeLimit < 1/2 := by
  unfold threeLimit
  have hx := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 2]

theorem twoLimit_bounds : 0 < twoLimit ∧ twoLimit < 1/2 := by
  unfold twoLimit
  have hx := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor <;> nlinarith [Real.sqrt_nonneg 3]

theorem limit_order : threeLimit < twoLimit := by
  have u : Real.sqrt 2 < 23/16 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have v : 55/32 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  unfold threeLimit twoLimit
  linarith

end
end Light
end LightScalarDefs

/-! ## 12. LightScalar -/
section LightScalar
/-! Rational minimisation and existence of exact maxima. -/
namespace Light
noncomputable section

/-- Direct contradiction witness q = F/(M+d), avoiding singular endpoints. -/
theorem rational_ceiling {d M F : ℝ} (hM : 0 < M) (hF : 0 ≤ F) (hFM : F ≤ M)
    (h : ∀ q : ℝ, 0 ≤ q → q < 1 → (1-q^2)*d ≤ (1+q^2)*M - 2*q*F) :
    d ≤ Real.sqrt (M^2-F^2) := by
  by_contra! hbad
  have hd := lt_of_le_of_lt (Real.sqrt_nonneg _) hbad
  have hp := add_pos hM hd
  let q := F / (M+d)
  have hq : q*(M+d)=F := div_mul_cancel₀ _ hp.ne'
  have hq0 : 0 ≤ q := div_nonneg hF hp.le
  have hq1 : q < 1 := (div_lt_one hp).mpr (by linarith)
  have hq2 := h q hq0 hq1
  have hh : (M+d)*(d^2-(M^2-F^2)) ≤ 0 := by
    calc
      _ = (M+d)^2*((1-q^2)*d-((1+q^2)*M-2*q*F))+(M+d)*(q*(M+d)-F)^2 := by ring
      _ ≤ 0 := by
        rw [hq, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hq2)
  have hp' : M^2-F^2 < d^2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ M^2-F^2 by nlinarith)
    nlinarith [Real.sqrt_nonneg (M^2-F^2)]
  exact (not_le.mpr (mul_pos hp (sub_pos.mpr hp'))) hh

theorem three_overlap {e r : ℝ} (he : 0 ≤ e) (hl : e ≤ threeLimit) (_hr : 0 ≤ r)
    (hre : r ≤ e) : 0 ≤ 1-e-r-Real.sqrt (e^2-r^2) := by
  have h : e^2+2*e ≤ 1 := by
    have h0 : e+1 ≤ Real.sqrt 2 := by unfold threeLimit at hl; linarith
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have ha : 0 ≤ 1-e-r := by linarith [threeLimit_bounds.2]
  rw [sub_nonneg, Real.sqrt_le_iff]
  exact ⟨ha,by nlinarith [sq_nonneg (2*r-(1-e))]⟩

theorem two_overlap {e r : ℝ} (he : 0 ≤ e) (hl : e ≤ twoLimit) (_hr : 0 ≤ r)
    (_hre : r ≤ e) : 0 ≤ Real.sqrt ((1-e)*(1-e-r))-Real.sqrt (e^2-r^2) := by
  have h : e^2+6*e ≤ 3 := by
    have h0 : e+3 ≤ 2*Real.sqrt 3 := by unfold twoLimit at hl; linarith
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [sub_nonneg]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (2*r-(1-e))])

theorem three_scalar {e r d : ℝ} (he : 0 ≤ e) (hl : e ≤ threeLimit) (hr : 0 ≤ r)
    (hre : r ≤ e)
    (h : ∀ q : ℝ, 0 ≤ q → q < 1 → (1-q^2)*d ≤
      (1-q^2)*r + (1-q)^2*(1-e-r) + (1+q^2)*e + 2*q*Real.sqrt (e^2-r^2)) :
    d ≤ threeAt e r := by
  unfold threeAt
  rw [← sub_le_iff_le_add']
  refine rational_ceiling (by linarith [threeLimit_bounds.2]) (three_overlap he hl hr hre)
    (by linarith [Real.sqrt_nonneg (e^2-r^2)]) ?_
  intro q hq hq'
  linarith only [h q hq hq']

theorem two_scalar {e r d : ℝ} (he : 0 ≤ e) (hl : e ≤ twoLimit) (hr : 0 ≤ r)
    (hre : r ≤ e)
    (h : ∀ q : ℝ, 0 ≤ q → q < 1 → (1-q^2)*d ≤
      (1-q^2)*r + (Real.sqrt (1-e-r)-q*Real.sqrt (1-e))^2 +
        (1+q^2)*e + 2*q*Real.sqrt (e^2-r^2)) :
    d ≤ twoAt e r := by
  have hl0 : 0 ≤ 1-e := by linarith [twoLimit_bounds.2]
  have hs0 : 0 ≤ 1-e-r := by linarith [twoLimit_bounds.2]
  have hsg : Real.sqrt ((1-e)*(1-e-r)) ≤ 1-e := by
    rw [Real.sqrt_le_iff]
    exact ⟨hl0,by nlinarith⟩
  unfold twoAt
  rw [← sub_le_iff_le_add']
  refine rational_ceiling (by linarith [twoLimit_bounds.2]) (two_overlap he hl hr hre)
    (by linarith [Real.sqrt_nonneg (e^2-r^2)]) ?_
  intro q hq hq'
  rw [Real.sqrt_mul hl0]
  linarith only [h q hq hq', Real.sq_sqrt hs0, congrArg (fun x => q^2*x) (Real.sq_sqrt hl0)]

theorem three_max (e : ℝ) (he : 0 ≤ e) :
    ∃ r, 0 ≤ r ∧ r ≤ e ∧ ∀ s, 0 ≤ s → s ≤ e → threeAt e s ≤ threeAt e r := by
  have hc : Continuous (threeAt e) := by unfold threeAt; fun_prop
  obtain ⟨r,hr,h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr he) hc.continuousOn
  exact ⟨r,hr.1,hr.2, fun _ hs hse => h ⟨hs,hse⟩⟩

theorem two_max (e : ℝ) (he : 0 ≤ e) :
    ∃ r, 0 ≤ r ∧ r ≤ e ∧ ∀ s, 0 ≤ s → s ≤ e → twoAt e s ≤ twoAt e r := by
  have hc : Continuous (twoAt e) := by unfold twoAt; fun_prop
  obtain ⟨r,hr,h⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr he) hc.continuousOn
  exact ⟨r,hr.1,hr.2, fun _ hs hse => h ⟨hs,hse⟩⟩


theorem three_perfect : ∃ r, 0 ≤ r ∧ r ≤ threeLimit ∧ threeAt threeLimit r = 1 := by
  let r := (1-threeLimit)/2
  have hr : 0 ≤ r := by unfold r; linarith [threeLimit_bounds.2]
  have he : r ≤ threeLimit := by
    unfold r threeLimit
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  refine ⟨r,hr,he,?_⟩
  have hx : threeLimit^2-r^2 = r^2 := by
    unfold r threeLimit
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  unfold threeAt
  rw [hx, Real.sqrt_sq hr, show 1-threeLimit-r-r=0 by unfold r;ring, zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero, Real.sqrt_sq (by linarith [threeLimit_bounds.2] : 0 ≤ 1-r)]
  ring

theorem two_perfect : ∃ r, 0 ≤ r ∧ r ≤ twoLimit ∧ twoAt twoLimit r = 1 := by
  let r := (1-twoLimit)/2
  have hr : 0 ≤ r := by unfold r; linarith [twoLimit_bounds.2]
  have he : r ≤ twoLimit := by
    unfold r twoLimit
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  refine ⟨r,hr,he,?_⟩
  have hx : twoLimit^2-r^2 = (1-twoLimit)*(1-twoLimit-r) := by
    unfold r twoLimit
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  unfold twoAt
  rw [hx, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero,
      Real.sqrt_sq (by linarith [twoLimit_bounds.2] : 0 ≤ 1-r/2)]
  ring

end
end Light
end LightScalar

/-! ## 13. LightCeiling -/
section LightCeiling
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Game
variable [FiniteDimensional ℂ E] {g : Game B S O P E} {e : ℝ}

/-- A single interval parameter bounds every finite-dimensional binary readout. -/
theorem Valid.three_upper (h : g.Valid e) (he : 0 ≤ e) (hl : e ≤ threeLimit) :
    ∃ r, 0 ≤ r ∧ r ≤ e ∧ g.distance ≤ threeAt e r := by
  obtain ⟨d,hD,hd,ha,hb⟩ := h.pad (by linarith [threeLimit_bounds.2])
  obtain ⟨f,hf,sc,fa,fb,diag⟩ := hD.rotate
  have a := fa.trans ha
  have b := fb.trans hb
  obtain ⟨hr,hu,_⟩ := hf.info a b
  refine ⟨_,hr,hu,?_⟩
  rw [← hd,← sc]
  apply three_scalar he hl hr hu
  intro q hq hq1
  simpa only [div_one] using hf.rational a b diag (γ := 1) one_pos le_rfl
    (by intro i; simp) q hq hq1

theorem scale_values {e r : ℝ} (hr : 0 ≤ r) (hre : r ≤ e) (hl : e < 1/2) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ (1-γ^2)*(1-e) = r ∧
    ∀ q : ℝ, (1-q/γ)^2*(1-e-r) = (Real.sqrt (1-e-r)-q*Real.sqrt (1-e))^2 := by
  let a := Real.sqrt (1-e-r)
  let b := Real.sqrt (1-e)
  have ap : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have bp : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have aa : a^2 = 1-e-r := Real.sq_sqrt (by linarith)
  have bb : b^2 = 1-e := Real.sq_sqrt (by linarith)
  refine ⟨a/b, div_pos ap bp, (div_le_one bp).mpr (by nlinarith), ?_, ?_⟩
  · rw [← bb, div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ bp.ne')]
    linarith
  · intro q
    change _ = (a-q*b)^2
    rw [← aa, ← mul_pow, sub_mul, div_div_eq_mul_div, div_mul_cancel₀ _ ap.ne',one_mul]

/-- With at most two prior receiver levels the same argument is strictly sharper. -/
theorem Valid.two_upper (h : g.Valid e) (dim : Fintype.card B ≤ 2)
    (he : 0 ≤ e) (hl : e ≤ twoLimit) :
    ∃ r, 0 ≤ r ∧ r ≤ e ∧ g.distance ≤ twoAt e r := by
  have hl' := lt_of_le_of_lt hl twoLimit_bounds.2
  obtain ⟨d,hD,hd,ha,hb⟩ := h.pad (by linarith)
  obtain ⟨f,hf,sc,fa,fb,diag⟩ := hD.rotate
  have a := fa.trans ha
  have b := fb.trans hb
  obtain ⟨hr,hu,_⟩ := hf.info a b
  obtain ⟨γ,hp,h1,hγ,hs⟩ := scale_values hr hu hl'
  have gap (i : B) : (1-γ^2)*(1-e) ≤ |difference f.x f.y i| := by
    rw [hγ, two_radius f.x f.y (by linarith [hf.nx,hf.ny]) dim i]
  refine ⟨_,hr,hu,?_⟩
  rw [← hd,← sc]
  apply two_scalar he hl hr hu
  intro q hq hq1
  rw [← hs q]
  exact hf.rational a b diag hp h1 gap q hq hq1
end Game
end
end Light
end LightCeiling

/-! ## 14. LightAttainDefs -/
section LightAttainDefs
namespace Light
noncomputable section

/-- An amplitude table with two unobserved columns. -/
abbrev Amp (d : ℕ) := Fin d → Fin 2 → ℂ
def colG {d : ℕ} (x y : Amp d) (i j : Fin 2) : ℂ := ∑ k, star (x k i) * y k j
def rowG {d : ℕ} (x y : Amp d) (i j : Fin d) : ℂ := ∑ k, star (x i k) * y j k
def massA {d : ℕ} (x : Amp d) : ℝ := ∑ i, ∑ j, Complex.normSq (x i j)

/-- X,Y are the two vacuum parts, X',Y' the single excitation parts.
U,V correspond to the first decision and U',V' to the second. The last
three Gram equalities preserve all column overlaps across both inputs. -/
def Achievable (d : ℕ) (e t : ℝ) : Prop :=
  ∃ (X Y X' Y' : Amp d) (U V U' V' : Amp 2),
    massA X = 1-e ∧ massA Y = 1-e ∧ massA X' = e ∧ massA Y' = e ∧
    (∀ i j, rowG X X i j + rowG X' X' i j = rowG Y Y i j + rowG Y' Y' i j) ∧
    (∀ i j, colG X X i j + colG X' X' i j = colG U U i j + colG U' U' i j) ∧
    (∀ i j, colG Y Y i j + colG Y' Y' i j = colG V V i j + colG V' V' i j) ∧
    (∀ i j, colG X Y i j + colG X' Y' i j = colG U V i j + colG U' V' i j) ∧
    massA U - massA V = t

end
end Light
end LightAttainDefs

/-! ## 15. LightAttainPure -/
section LightAttainPure
namespace Light
noncomputable section

/-- A two-dimensional replacement of two pure factors with unchanged Gram
matrix. The first output is the guess for the first factor. This includes
coincident, opposite, zero and orthogonal vectors. -/
theorem pure_meter {m n h : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hle : n ≤ m)
    (hgram : h^2 ≤ m*n) :
    ∃ x y z w : ℝ, x^2 + z^2 = m ∧ y^2 + w^2 = n ∧ x*y + z*w = h ∧
      x^2 - y^2 = (m-n)/2 + Real.sqrt (((m+n)/2)^2-h^2) := by
  let a := Real.sqrt ((m+n)/2 + h)
  let b := Real.sqrt ((m+n)/2 - h)
  let D := Real.sqrt (((m+n)/2)^2-h^2)
  have hdn : 0 ≤ ((m+n)/2)^2-h^2 := by nlinarith [sq_nonneg (m-n)]
  have hda : 0 ≤ (m+n)/2 + h := by
    by_contra! hneg
    nlinarith [mul_neg_of_neg_of_pos hneg (show 0 < (m+n)/2 - h by linarith)]
  have hdb : 0 ≤ (m+n)/2 - h := by
    by_contra! hneg
    nlinarith [mul_neg_of_neg_of_pos hneg (show 0 < (m+n)/2 + h by linarith)]
  have ha : a^2 = (m+n)/2 + h := Real.sq_sqrt hda
  have hb : b^2 = (m+n)/2 - h := Real.sq_sqrt hdb
  have hab : a*b = D := by
    unfold a b D
    rw [← Real.sqrt_mul hda]
    congr 1
    ring
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hmv : m-n ≤ 2*D := by
    by_contra! hv
    have hn' := Real.sq_sqrt hdn
    change D^2 = _ at hn'
    nlinarith [mul_pos (sub_pos.mpr hv) (show 0 < m-n+2*D by linarith)]
  obtain ⟨c, d, hcd, hbal⟩ : ∃ c d : ℝ, c^2+d^2=1/2 ∧ 4*D*(c^2-d^2)=m-n := by
    by_cases hz : D = 0
    · refine ⟨1/2, 1/2, by norm_num, ?_⟩
      rw [hz]
      linarith
    have hp : 0 < D := hD.lt_of_ne (Ne.symm hz)
    let t := (m-n)/(8*D)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hle) (by positivity)
    have ht' : t ≤ 1/4 := by
      unfold t
      rw [div_le_iff₀ (by positivity : 0 < 8*D)]
      linarith
    have ht'' : t*(8*D) = m-n := div_mul_cancel₀ _ (by positivity)
    refine ⟨Real.sqrt (1/4+t),Real.sqrt (1/4-t), ?_⟩
    rw [Real.sq_sqrt (by linarith : 0 ≤ 1/4+t), Real.sq_sqrt (by linarith : 0 ≤ 1/4-t)]
    exact ⟨by ring, by linear_combination ht''⟩
  rw [← hab] at hbal
  refine ⟨(a+b)*c, (a-b)*c, (a-b)*d, (a+b)*d, ?_, ?_, ?_, ?_⟩
  · linear_combination (a^2+b^2)*hcd + hbal/2 + ha/2 + hb/2
  · linear_combination (a^2+b^2)*hcd - hbal/2 + ha/2 + hb/2
  · linear_combination (a^2-b^2)*hcd + ha/2 - hb/2
  · change _ = _ + D
    linear_combination 2*a*b*hcd + hbal/2 + hab

end
end Light
end LightAttainPure

/-! ## 16. LightAttain -/
section LightAttain
namespace Light
noncomputable section
set_option maxHeartbeats 800000

private theorem root_data {e r : ℝ} (he : 0 ≤ e) (hle : e ≤ 1/2)
    (hr : 0 ≤ r) (hre : r ≤ e) :
    ∃ a b t s u : ℝ,
      t^2 = r ∧ s^2 = 1-e-r ∧ u^2 = 1-e ∧ a^2+b^2 = e ∧ a^2-b^2 = r ∧
      2*a*b = Real.sqrt (e^2-r^2) ∧ u*s = Real.sqrt ((1-e)*(1-e-r)) := by
  let a := Real.sqrt ((e+r)/2)
  let b := Real.sqrt ((e-r)/2)
  have ha : a^2 = (e+r)/2 := Real.sq_sqrt (by linarith)
  have hb : b^2 = (e-r)/2 := Real.sq_sqrt (by linarith)
  refine ⟨a, b, Real.sqrt r, Real.sqrt (1-e-r), Real.sqrt (1-e),
    Real.sq_sqrt hr, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith),
    by linarith, by linarith, ?_, (Real.sqrt_mul (by linarith : 0 ≤ 1-e) _).symm⟩
  have eq : (2*a*b)^2 = e^2-r^2 := by
    rw [mul_pow, mul_pow, ha, hb]
    ring
  rw [← eq, Real.sqrt_sq (by unfold a b; positivity)]

/-- A common four-column Gram across both inputs, with an exact three-level
realisation of the score. The signal is just vacuum plus one excitation. -/
theorem achieve3 {e r : ℝ} (he : 0 ≤ e) (hle : e ≤ 1/2) (hr : 0 ≤ r) (hre : r ≤ e) :
    Achievable 3 e (threeAt e r) := by
  obtain ⟨a,b,t,s,u,ht,hs,hu,hab,hab',hk,_⟩ := root_data he hle hr hre
  let h := 1-e-r-Real.sqrt (e^2-r^2)
  have hh : h^2 ≤ (1-r)*(1-r) := by
    have lo : 0 ≤ 1-r+h := by
      unfold h
      rw [← hk]
      nlinarith [sq_nonneg (a-b)]
    have hi : 0 ≤ 1-r-h := by
      unfold h
      linarith [Real.sqrt_nonneg (e^2-r^2)]
    nlinarith [mul_nonneg lo hi]
  obtain ⟨x,y,z,w,hx,hy,hxy,hd⟩ :=
    pure_meter (by linarith) (by linarith) (by rfl) hh
  have hxy' : x*y+z*w = s^2-2*a*b := by rw [hxy,hs,hk]
  let X : Amp 3 := ![![0,0], ![0,t], ![s,0]]
  let Y : Amp 3 := ![![0,t], ![0,0], ![s,0]]
  let X' : Amp 3 := ![![a,0], ![b,0], ![0,0]]
  let Y' : Amp 3 := ![![-b,0], ![-a,0], ![0,0]]
  let U : Amp 2 := ![![x,0], ![0,t]]
  let V : Amp 2 := ![![y,0], ![0,0]]
  let U' : Amp 2 := ![![z,0], ![0,0]]
  let V' : Amp 2 := ![![w,0], ![0,t]]
  refine ⟨X,Y,X',Y',U,V,U',V',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try
      intro i j
      fin_cases i <;> fin_cases j
  all_goals
    simp [massA, rowG, colG, Fin.sum_univ_three, Fin.sum_univ_two,
      X,Y,X',Y',U,V,U',V', Complex.ext_iff, Complex.normSq_apply]
  all_goals try linarith
  unfold threeAt
  rw [show ((1-r)+(1-r))/2 = 1-r by ring, show ((1-r)-(1-r))/2 = 0 by ring] at hd
  unfold h at hd
  linarith

/-- The matching construction for a receiver with just two levels.
There is only one identifying flag, on the second input. -/
theorem achieve2 {e r : ℝ} (he : 0 ≤ e) (hle : e ≤ 1/2) (hr : 0 ≤ r) (hre : r ≤ e) :
    Achievable 2 e (twoAt e r) := by
  obtain ⟨a,b,t,s,u,ht,hs,hu,hab,hab',hk,hu'⟩ := root_data he hle hr hre
  let h := Real.sqrt ((1-e)*(1-e-r)) - Real.sqrt (e^2-r^2)
  have hh : h^2 ≤ 1*(1-r) := by
    have h1 : u^2 + b^2 + a^2 = 1 := by linarith
    have h2 : s^2 + a^2 + b^2 = 1-r := by linarith
    have id : 1*(1-r)-h^2 = (u*a+b*s)^2 + (u*b+a*s)^2 + (a^2-b^2)^2 := by
      unfold h
      rw [← hu', ← hk, ← h2, ← h1]
      ring
    apply sub_nonneg.mp
    rw [id]
    positivity
  obtain ⟨x,y,z,w,hx,hy,hxy,hd⟩ :=
    pure_meter (by linarith) (by linarith) (by linarith) hh
  have hxy' : x*y+z*w = u*s-2*a*b := by rw [hxy,hu',hk]
  let X : Amp 2 := ![![u,0], ![0,0]]
  let Y : Amp 2 := ![![s,0], ![0,t]]
  let X' : Amp 2 := ![![b,0], ![a,0]]
  let Y' : Amp 2 := ![![-a,0], ![-b,0]]
  let U : Amp 2 := ![![x,0], ![0,0]]
  let V : Amp 2 := ![![y,0], ![0,0]]
  let U' : Amp 2 := ![![z,0], ![0,0]]
  let V' : Amp 2 := ![![w,0], ![0,t]]
  refine ⟨X,Y,X',Y',U,V,U',V',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try
      intro i j
      fin_cases i <;> fin_cases j
  all_goals
    simp [massA, rowG, colG, Fin.sum_univ_two,
      X,Y,X',Y',U,V,U',V', Complex.ext_iff, Complex.normSq_apply]
  all_goals try linarith
  unfold twoAt
  rw [show (1+(1-r))/2 = 1-r/2 by ring, show (1-(1-r))/2 = r/2 by ring] at hd
  rw [sq x, sq y] at hd
  exact hd

end
end Light
end LightAttain

/-! ## 17. LightAttainGame -/
section LightAttainGame
/-! Application of the explicit column identities to arbitrary tests on
the inaccessible environment. The two inputs use a common readout. -/

namespace Light
noncomputable section

private abbrev Env2 := EuclideanSpace ℂ (Fin 2)
variable {d : ℕ}

private def tab (X : Amp d) (i : Fin d) : Env2 := WithLp.toLp 2 (X i)
private def oneRow (X : Amp d) (i : Unit × Fin d) : Env2 := tab X i.2

private theorem tab_inner (X Y : Amp d) (i j : Fin d) :
    inner ℂ (tab X i) (tab Y j) = rowG X Y i j := by
  simp [tab, EuclideanSpace.inner_toLp_toLp, dotProduct, rowG, mul_comm]

private theorem tab_mass (X : Amp d) : mass (tab X) = massA X := by
  simp only [mass_re, massA, corr, LinearMap.id_apply, tab_inner, rowG,
    Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

private theorem one_mass (X : Amp d) : mass (oneRow X) = massA X := by
  rw [← tab_mass]
  simp [mass, oneRow, Fintype.sum_prod_type]

private theorem one_corr (X Y : Amp d) (L : Env2 →ₗ[ℂ] Env2) :
    corr (oneRow X) (oneRow Y) L = corr (tab X) (tab Y) L := by
  simp [corr, oneRow, Fintype.sum_prod_type]

private theorem tab_corr (X Y : Amp d) (L : Env2 →ₗ[ℂ] Env2) :
    corr (tab X) (tab Y) L =
    ∑ i, ∑ j, colG X Y i j * L (EuclideanSpace.basisFun (Fin 2) ℂ j) i := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have aux (k : Fin d) :
      inner ℂ (tab X k) (L (tab Y k)) =
        ∑ i, ∑ j, (star (X k i) * Y k j) * L (b j) i := by
    have rep : L (tab Y k) = ∑ j, Y k j • L (b j) := by
      rw [← b.sum_repr (tab Y k), map_sum]
      simp only [map_smul]
      rfl
    rw [rep, inner_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change Y k j * (L (b j) i * star (X k i)) = _
    ring
  unfold corr
  simp_rw [aux]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [colG, Finset.sum_mul, b]

private theorem col_same {X Y X' Y' : Amp d} {U V U' V' : Amp 2}
    (h : ∀ i j, colG X Y i j + colG X' Y' i j = colG U V i j + colG U' V' i j) :
    Same (joinR (tab X) (oneRow X')) (joinR (tab Y) (oneRow Y'))
      (joinR (tab U) (tab U')) (joinR (tab V) (tab V')) := by
  intro L
  simp only [corr_join, one_corr, tab_corr, ← Finset.sum_add_distrib, ← add_mul, h]

private theorem col_swap (X Y : Amp d) (i j : Fin 2) : star (colG X Y j i) = colG Y X i j := by
  simp only [colG, star_sum, star_mul, star_star]

/-- The amplitude constructions are games with one excitation mode, where
the constrained readout moments hold for every complex linear map. -/
theorem Achievable.game {d : ℕ} {e t : ℝ} (h : Achievable d e t) :
    ∃ g : Game (Fin d) Unit (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 2)),
      g.Valid e ∧ g.distance = t := by
  obtain ⟨X,Y,X',Y',U,V,U',V',mx,my,mx',my',mg,xx,yy,xy,score⟩ := h
  refine ⟨⟨tab X,tab Y,oneRow X',oneRow Y',tab U,tab V,tab U',tab V'⟩,
    ⟨?_,?_,?_,?_,?_,⟨col_same xx,col_same yy,col_same xy,col_same ?_⟩⟩,?_⟩
  · simp [tab_mass,one_mass,mx,mx']
  · simp [tab_mass,one_mass,my,my']
  · simp [one_mass,mx']
  · simp [one_mass,my']
  · intro i j
    simpa [Game.marginal,oneRow,tab_inner] using mg i j
  · intro i j
    simpa only [star_add, col_swap] using congrArg star (xy j i)
  · simpa only [Game.distance, tab_mass] using score

end
end Light
end LightAttainGame

/-! ## 18. LightScalarExtra -/
section LightScalarExtra
/-! Strictness away from the thresholds. No numerical optimisation or
differentiation is needed even to separate the two curves strictly. -/
namespace Light
noncomputable section

theorem three_overlap_pos {e r : ℝ} (he : 0 ≤ e) (hl : e < threeLimit) (_hr : 0 ≤ r)
    (hre : r ≤ e) : 0 < 1-e-r-Real.sqrt (e^2-r^2) := by
  have h : e^2+2*e < 1 := by
    have h0 : e+1 < Real.sqrt 2 := by unfold threeLimit at hl; linarith
    nlinarith [(Real.lt_sqrt (show 0 ≤ e+1 by linarith)).mp h0]
  rw [sub_pos,Real.sqrt_lt' (show 0 < 1-e-r by linarith [threeLimit_bounds.2])]
  nlinarith [sq_nonneg (2*r-(1-e))]

theorem two_overlap_pos {e r : ℝ} (he : 0 ≤ e) (hl : e < twoLimit) (hr : 0 ≤ r)
    (hre : r ≤ e) : 0 < Real.sqrt ((1-e)*(1-e-r))-Real.sqrt (e^2-r^2) := by
  have h : e^2+6*e < 3 := by
    have h0 : (e+3)/2 < Real.sqrt 3 := by unfold twoLimit at hl; linarith
    nlinarith [(Real.lt_sqrt (show 0 ≤ (e+3)/2 by linarith)).mp h0]
  rw [sub_pos]
  exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith [sq_nonneg (2*r-(1-e))])

theorem three_lt_one {e r : ℝ} (he : 0 ≤ e) (hl : e < threeLimit) (hr : 0 ≤ r)
    (hre : r ≤ e) : threeAt e r < 1 := by
  unfold threeAt
  rw [← lt_sub_iff_add_lt', Real.sqrt_lt' (show 0 < 1-r by linarith [threeLimit_bounds.2])]
  exact sub_lt_self _ (pow_pos (three_overlap_pos he hl hr hre) _)

theorem two_lt_one {e r : ℝ} (he : 0 ≤ e) (hl : e < twoLimit) (hr : 0 ≤ r)
    (hre : r ≤ e) : twoAt e r < 1 := by
  unfold twoAt
  rw [← lt_sub_iff_add_lt', Real.sqrt_lt' (show 0 < 1-r/2 by linarith [twoLimit_bounds.2])]
  exact sub_lt_self _ (pow_pos (two_overlap_pos he hl hr hre) _)

/-- A pointwise strict comparison at the same positive r. -/
theorem two_lt_three {e r : ℝ} (he : 0 < e) (hl : e < threeLimit)
    (hr : 0 < r) (hre : r ≤ e) : twoAt e r < threeAt e r := by
  let k := Real.sqrt (e^2-r^2)
  let a := Real.sqrt ((1-e)*(1-e-r))
  let f := 1-e-r-k
  let v := Real.sqrt ((1-r)^2-f^2)
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hf : 0 < f := three_overlap_pos he.le hl hr.le hre
  have hx : f < 1-r := by unfold f; linarith
  have ha : a^2 = (1-e)*(1-e-r) :=
    Real.sq_sqrt (mul_nonneg (by linarith [threeLimit_bounds.2]) (by linarith [threeLimit_bounds.2]))
  have ha' : a ≤ 1-e-r/2 := by
    unfold a
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith [threeLimit_bounds.2],by nlinarith [sq_nonneg r]⟩
  have hdiff : r*f ≤ (a-k)^2-f^2 := by
    unfold f
    nlinarith only [ha,mul_nonneg hk (sub_nonneg.mpr ha')]
  have hv : v^2 = (1-r)^2-f^2 := Real.sq_sqrt (by nlinarith)
  have hlow : 1-r-f < v := by
    apply (Real.lt_sqrt (by linarith : 0 ≤ 1-r-f)).mpr
    nlinarith [mul_pos hf (sub_pos.mpr hx)]
  change r/2 + Real.sqrt ((1-r/2)^2-(a-k)^2) < r + v
  rw [← lt_sub_iff_add_lt',Real.sqrt_lt' (show 0 < r+v-r/2 by linarith)]
  nlinarith only [hdiff,hv,mul_lt_mul_of_pos_left hlow hr]


/-- Construct a positive point beating the unassisted (r=0) value. -/
theorem two_improves_zero {e : ℝ} (he : 0 < e) (hl : e ≤ twoLimit) :
    ∃ r, 0 < r ∧ r ≤ e ∧ twoAt e 0 < twoAt e r := by
  let d := Real.sqrt (1-(1-2*e)^2)
  have hu := lt_of_le_of_lt hl twoLimit_bounds.2
  have hd : d^2 = 1-(1-2*e)^2 := Real.sq_sqrt (by nlinarith)
  have hd0 : 2*e < d := by
    exact (Real.lt_sqrt (by linarith : 0 ≤ 2*e)).mpr (by nlinarith)
  have hd1 : d ≤ 1 := by nlinarith
  have hz : twoAt e 0 = d := by
    have hz0 : 0 ≤ 1-e := by linarith
    unfold twoAt d
    rw [zero_div,zero_add,sub_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      sub_zero,Real.sqrt_sq he.le,← pow_two,Real.sqrt_sq hz0,one_pow]
    congr 2
    ring
  let r := e*(d-2*e)/4
  have hr : 0 < r := by unfold r; exact div_pos (mul_pos he (sub_pos.mpr hd0)) (by norm_num)
  have hre : r ≤ e := by unfold r; nlinarith
  let k := Real.sqrt (e^2-r^2)
  let t := e-k
  let a := Real.sqrt ((1-e)*(1-e-r))
  have hk : k^2 = e^2-r^2 := Real.sq_sqrt (by nlinarith)
  have ht : 0 ≤ t := by unfold t; nlinarith
  have hcost : t*e ≤ r^2 := by
    have hk0 : 0 ≤ k := Real.sqrt_nonneg _
    have ht' := mul_nonneg ht hk0
    unfold t at ht' ⊢
    nlinarith only [ht',hk]
  have hsmall : t ≤ r := by nlinarith
  have ha : a ≤ 1-e-r/2 := by
    unfold a
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith [sq_nonneg r]⟩
  have hg : 0 ≤ a-k := two_overlap he.le hl hr.le hre
  have hm : a-k ≤ (1-2*e)-r/2+t := by unfold t; linarith
  have hp : (a-k)^2 ≤ ((1-2*e)-r/2+t)^2 := by nlinarith
  have hq : (a-k)^2 ≤ (1-2*e)^2 - (1-2*e)*r + 2*t + r^2/4 := by
    nlinarith only [hp,mul_nonneg ht (sub_nonneg.mpr hsmall),mul_nonneg he.le ht]
  have hsharp : 0 < r*(d-2*e)-2*t-r^2/4 := by
    have hr0 : e*(d-2*e)=4*r := by unfold r; ring
    apply pos_of_mul_pos_right _ he.le
    nlinarith only [hcost,congrArg (fun x : ℝ => x*r) hr0,
      mul_pos (show 0 < 8-e by linarith) (pow_pos hr 2)]
  refine ⟨r,hr,hre,?_⟩
  rw [hz]
  change d < r/2 + Real.sqrt ((1-r/2)^2 - (a-k)^2)
  rw [← sub_lt_iff_lt_add',Real.lt_sqrt (show 0 ≤ d-r/2 by linarith)]
  nlinarith only [hd,hq,hsharp]

/-- Every two-level strategy in the subcritical range can be beaten. -/
theorem strict_advantage {e r : ℝ} (he : 0 < e) (hl : e < threeLimit)
    (hr : 0 ≤ r) (hre : r ≤ e) :
    ∃ s, 0 ≤ s ∧ s ≤ e ∧ twoAt e r < threeAt e s := by
  rcases hr.eq_or_lt with h0|hp
  · subst r
    obtain ⟨s,hs,hse,h⟩ := two_improves_zero he (hl.trans limit_order).le
    exact ⟨s,hs.le,hse,h.trans (two_lt_three he hl hs hse)⟩
  exact ⟨r,hr,hre,two_lt_three he hl hp hre⟩

end
end Light
end LightScalarExtra

/-! ## 19. LightScalarUnique -/
section LightScalarUnique
/-! Strict midpoint improvement and uniqueness of the scalar optimizers.
A circle chord estimate replaces any differentiation at the endpoints. -/
namespace Light
noncomputable section

private theorem midpoint_dist {m n s t f g h : ℝ} (hf : 0 ≤ f) (hf' : f ≤ m)
    (hg : 0 ≤ g) (hg' : g ≤ n) (hh : 0 ≤ h) (hh' : 2*h < f+g)
    (ha : 2*s = m+n) (hb : 2*t = 2-m-n) :
    ((1-m+Real.sqrt (m^2-f^2))+(1-n+Real.sqrt (n^2-g^2)))/2 <
      t+Real.sqrt (s^2-h^2) := by
  let u := Real.sqrt (m^2-f^2)
  let v := Real.sqrt (n^2-g^2)
  have hu : u^2 = m^2-f^2 := Real.sq_sqrt (by nlinarith)
  have hv : v^2 = n^2-g^2 := Real.sq_sqrt (by nlinarith)
  have hcs : f*g+u*v ≤ m*n := by
    have hmn : 0 ≤ m*n := mul_nonneg (hf.trans hf') (hg.trans hg')
    have hm : (f*g+u*v)^2 + (f*v-u*g)^2 = (m*n)^2 := by
      calc
        _ = (f^2+u^2)*(g^2+v^2) := by ring
        _ = _ := by rw [hu,hv];ring
    nlinarith only [hmn,hm,sq_nonneg (f*v-u*g)]
  have hz : ((u+v)/2)^2 < s^2-h^2 := by
    have hsum : (2*h)^2 < (f+g)^2 := by nlinarith
    have ha' := congrArg (fun x : ℝ => x^2) ha
    linarith only [ha',hsum,hcs,hu,hv]
  have hlt := (Real.lt_sqrt (show 0 ≤ (u+v)/2 from div_nonneg
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num))).mpr hz
  change ((1-m+u)+(1-n+v))/2 < _
  linarith only [hb,hlt]

private theorem scaled_k {e r a k : ℝ} (he : 0 ≤ e) (hl : e < 1/2)
    (hr : 0 ≤ r) (hre : r ≤ e) (ha : a^2 = (1-e)*(1-e-r)) (hk : k^2 = e^2-r^2) :
    ((1-e)*k)^2 ≤ (Real.sqrt 2*e*a)^2 := by
  have hp : (1-e)*(e-r) ≤ e*(1-e-r) := by nlinarith
  rw [mul_pow,hk,mul_pow,ha,mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hq := mul_le_mul hp (add_le_add_right hre e) (by linarith : 0 ≤ e+r)
      (mul_nonneg he (by linarith : 0 ≤ 1-e-r))
  linarith only [mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ 1-e)]

private theorem chord {e x y a b k l : ℝ} (he : 0 ≤ e) (hl : e < 1/2)
    (hx : 0 ≤ x) (hxe : x ≤ e) (hy : 0 ≤ y) (hye : y ≤ e)
    (ha : 0 < a) (ha' : a^2 = (1-e)*(1-e-x))
    (hb : 0 < b) (hb' : b^2 = (1-e)*(1-e-y))
    (hk : 0 ≤ k) (hk' : k^2 = e^2-x^2)
    (hl0 : 0 ≤ l) (hl' : l^2 = e^2-y^2) :
    (a-b)^2 ≤ (x-y)^2+(k-l)^2 := by
  have hka : (1-e)*k ≤ Real.sqrt 2*e*a := by
    have hz : 0 ≤ Real.sqrt 2*e*a := by positivity
    nlinarith only [hz,scaled_k he hl hx hxe ha' hk']
  have hlb : (1-e)*l ≤ Real.sqrt 2*e*b := by
    have hz : 0 ≤ Real.sqrt 2*e*b := by positivity
    nlinarith only [hz,scaled_k he hl hy hye hb' hl']
  have hboth : (1-e)*(k+l) ≤ Real.sqrt 2*e*(a+b) := by linarith only [hka,hlb]
  have hh : ((1-e)*(k+l))^2 ≤ 2*e^2*(a+b)^2 := by
    have hms : 0 ≤ (1-e)*(k+l) := mul_nonneg (by linarith) (by positivity)
    have hz : ((1-e)*(k+l))^2 ≤ (Real.sqrt 2*e*(a+b))^2 := by nlinarith only [hms,hboth]
    rw [mul_pow (Real.sqrt 2*e), mul_pow (Real.sqrt 2),Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)] at hz
    exact hz
  have hh' : ((1-e)*(k+l))^2 ≤ ((x+y)^2+(k+l)^2)*(a+b)^2 := by
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hx hy,mul_nonneg hk hl0]) (sq_nonneg _)
  by_cases hkl : k+l=0
  · have hxy : x=y := by nlinarith
    have hab : a=b := by nlinarith
    rw [hab,sub_self]
    nlinarith
  have haux : ((a-b)*(a+b))^2*(k+l)^2 ≤
      ((x-y)^2*(k+l)^2+((k-l)*(k+l))^2)*(a+b)^2 := by
    rw [show (a-b)*(a+b)=(1-e)*(y-x) by linarith only [ha',hb'],
      show (k-l)*(k+l)=(y-x)*(x+y) by linarith only [hk',hl']]
    linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg (x-y))]
  have hpos : 0 < (a+b)^2*(k+l)^2 := mul_pos (by positivity) (sq_pos_of_ne_zero hkl)
  apply le_of_mul_le_mul_right _ hpos
  linarith only [haux]



private theorem k_mid {e x y : ℝ}
    (hx : 0 ≤ x) (hxe : x ≤ e) (hy : 0 ≤ y) (hye : y ≤ e) (hne : x ≠ y) :
    Real.sqrt (e^2-x^2)+Real.sqrt (e^2-y^2) <
      2*Real.sqrt (e^2-((x+y)/2)^2) := by
  have hk := Real.sq_sqrt (show 0 ≤ e^2-x^2 by nlinarith)
  have hl := Real.sq_sqrt (show 0 ≤ e^2-y^2 by nlinarith)
  have hm := Real.sq_sqrt (show 0 ≤ e^2-((x+y)/2)^2 by nlinarith [sq_nonneg (x-y)])
  nlinarith only [hk,hl,hm,Real.sqrt_nonneg (e^2-((x+y)/2)^2),
    sq_nonneg (Real.sqrt (e^2-x^2)-Real.sqrt (e^2-y^2)),sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

/-- Strict midpoint convexity of the two-level overlap. -/
private theorem g_mid {e x y : ℝ} (he : 0 ≤ e) (hl : e < twoLimit)
    (hx : 0 ≤ x) (hxe : x ≤ e) (hy : 0 ≤ y) (hye : y ≤ e) (hne : x ≠ y) :
    2*(Real.sqrt ((1-e)*(1-e-(x+y)/2)) - Real.sqrt (e^2-((x+y)/2)^2)) <
      (Real.sqrt ((1-e)*(1-e-x))-Real.sqrt (e^2-x^2)) +
        (Real.sqrt ((1-e)*(1-e-y))-Real.sqrt (e^2-y^2)) := by
  let a := Real.sqrt ((1-e)*(1-e-x))
  let b := Real.sqrt ((1-e)*(1-e-y))
  let c := Real.sqrt ((1-e)*(1-e-(x+y)/2))
  let k := Real.sqrt (e^2-x^2)
  let l := Real.sqrt (e^2-y^2)
  let m := Real.sqrt (e^2-((x+y)/2)^2)
  have hu := hl.trans twoLimit_bounds.2
  have ha : a^2 = (1-e)*(1-e-x) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hb : b^2 = (1-e)*(1-e-y) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hc : c^2 = (1-e)*(1-e-(x+y)/2) := Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  have hk : k^2 = e^2-x^2 := Real.sq_sqrt (by nlinarith)
  have hl' : l^2 = e^2-y^2 := Real.sq_sqrt (by nlinarith)
  have hm : m^2 = e^2-((x+y)/2)^2 := Real.sq_sqrt (by nlinarith [sq_nonneg (x-y)])
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hl0 : 0 ≤ l := Real.sqrt_nonneg _
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hka : k < a := sub_pos.mp (two_overlap_pos he hl hx hxe)
  have hlb : l < b := sub_pos.mp (two_overlap_pos he hl hy hye)
  have hmc : m < c := sub_pos.mp (two_overlap_pos he hl (by linarith : 0 ≤ (x+y)/2) (by linarith))
  have hch := chord he hu hx hxe hy hye (hk0.trans_lt hka) ha (hl0.trans_lt hlb) hb hk0 hk hl0 hl'
  have hlt : k+l < 2*m := k_mid hx hxe hy hye hne
  have hv : (2*c-(a+b))*(2*c+(a+b)) ≤ (2*m-(k+l))*(2*m+(k+l)) := by
    linarith only [ha,hb,hc,hk,hl',hm,hch]
  have hv' : (2*m-(k+l))*(2*m+(k+l)) < (2*m-(k+l))*(2*c+(a+b)) :=
    mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hlt)
  have hw := lt_of_mul_lt_mul_right (hv.trans_lt hv') (by linarith : 0 ≤ 2*c+(a+b))
  change 2*(c-m)<(a-k)+(b-l)
  linarith only [hw]


theorem two_strict_mid {e x y : ℝ} (he : 0 ≤ e) (hl : e < twoLimit)
    (hx : 0 ≤ x) (hxe : x ≤ e) (hy : 0 ≤ y) (hye : y ≤ e) (hne : x ≠ y) :
    (twoAt e x + twoAt e y)/2 < twoAt e ((x+y)/2) := by
  have hug := hl.trans twoLimit_bounds.2
  have aux : ∀ z : ℝ, 0 ≤ z → z ≤ e →
      Real.sqrt ((1-e)*(1-e-z))-Real.sqrt (e^2-z^2) ≤ 1-z/2 := by
    intro z hz hze
    have hsq : Real.sqrt ((1-e)*(1-e-z)) ≤ 1-e := by
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith,by nlinarith⟩
    linarith only [Real.sqrt_nonneg (e^2-z^2),hsq,hze,hz]
  have hp := midpoint_dist (two_overlap he hl.le hx hxe) (aux x hx hxe)
    (two_overlap he hl.le hy hye) (aux y hy hye)
    (two_overlap he hl.le (by linarith : 0 ≤ (x+y)/2) (by linarith))
    (g_mid he hl hx hxe hy hye hne)
    (by ring : 2*(1-((x+y)/2)/2) = (1-x/2)+(1-y/2))
    (by ring : 2*(((x+y)/2)/2) = 2-(1-x/2)-(1-y/2))
  rw [sub_sub_cancel,sub_sub_cancel] at hp
  exact hp

theorem three_strict_mid {e x y : ℝ} (he : 0 ≤ e) (hl : e < threeLimit)
    (hx : 0 ≤ x) (hxe : x ≤ e) (hy : 0 ≤ y) (hye : y ≤ e) (hne : x ≠ y) :
    (threeAt e x + threeAt e y)/2 < threeAt e ((x+y)/2) := by
  have hp := midpoint_dist (three_overlap he hl.le hx hxe)
    (by linarith [Real.sqrt_nonneg (e^2-x^2)] : 1-e-x-Real.sqrt (e^2-x^2) ≤ 1-x)
    (three_overlap he hl.le hy hye)
    (by linarith [Real.sqrt_nonneg (e^2-y^2)] : 1-e-y-Real.sqrt (e^2-y^2) ≤ 1-y)
    (three_overlap he hl.le (by linarith : 0 ≤ (x+y)/2) (by linarith))
    (by linarith only [k_mid hx hxe hy hye hne])
    (by ring : 2*(1-((x+y)/2)) = (1-x)+(1-y))
    (by ring : 2*((x+y)/2) = 2-(1-x)-(1-y))
  rw [sub_sub_cancel,sub_sub_cancel] at hp
  exact hp

theorem three_max_unique {e : ℝ} (he : 0 ≤ e) (hl : e < threeLimit) :
    ∃! r, 0 ≤ r ∧ r ≤ e ∧ ∀ s, 0 ≤ s → s ≤ e → threeAt e s ≤ threeAt e r := by
  obtain ⟨r,hr,hre,hr'⟩ := three_max e he
  refine ⟨r,⟨hr,hre,hr'⟩,?_⟩
  rintro s ⟨hs,hse,hs'⟩
  by_contra hne
  have hmid := three_strict_mid he hl hs hse hr hre hne
  have hmid0 : 0 ≤ (s+r)/2 := by linarith
  have hmide : (s+r)/2 ≤ e := by linarith
  linarith only [hmid,hr' _ hmid0 hmide,hs' _ hmid0 hmide]

theorem two_max_unique {e : ℝ} (he : 0 ≤ e) (hl : e < twoLimit) :
    ∃! r, 0 ≤ r ∧ r ≤ e ∧ ∀ s, 0 ≤ s → s ≤ e → twoAt e s ≤ twoAt e r := by
  obtain ⟨r,hr,hre,hr'⟩ := two_max e he
  refine ⟨r,⟨hr,hre,hr'⟩,?_⟩
  rintro s ⟨hs,hse,hs'⟩
  by_contra hne
  have hmid := two_strict_mid he hl hs hse hr hre hne
  have hmid0 : 0 ≤ (s+r)/2 := by linarith
  have hmide : (s+r)/2 ≤ e := by linarith
  linarith only [hmid,hr' _ hmid0 hmide,hs' _ hmid0 hmide]

end
end Light
end LightScalarUnique

/-! ## 20. LightScalarQuarter -/
section LightScalarQuarter
/-!
Exact numerical certificates at e = 1/4.
For d a target distance, write the radical constraint as
√((1-x)²-(√B-√C)²) ≤ d-x and eliminate the two roots.
A quartic remains. No optimizer output is trusted.
-/

namespace Light
noncomputable section

private theorem quartic {b c d x : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : x < d)
    (hn : 0 ≤ b+c-(1-d)*(1+d-2*x))
    (h : 0 ≤ (b+c-(1-d)*(1+d-2*x))^2-4*b*c) :
    x+Real.sqrt ((1-x)^2-(Real.sqrt b-Real.sqrt c)^2) ≤ d := by
  have hs : 2*Real.sqrt b*Real.sqrt c ≤ b+c-(1-d)*(1+d-2*x) := by
    have hsq : (2*Real.sqrt b*Real.sqrt c)^2 = 4*b*c := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hc]
      ring
    nlinarith only [hsq,h,hn]
  rw [← le_sub_iff_add_le',Real.sqrt_le_iff]
  exact ⟨sub_nonneg.mpr hx.le, by nlinarith only [hs,Real.sq_sqrt hb,Real.sq_sqrt hc]⟩

private theorem quartic_lt {b c d x : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : x < d)
    (hn : 0 ≤ b+c-(1-d)*(1+d-2*x))
    (h : 0 < (b+c-(1-d)*(1+d-2*x))^2-4*b*c) :
    x+Real.sqrt ((1-x)^2-(Real.sqrt b-Real.sqrt c)^2) < d := by
  have hs : 2*Real.sqrt b*Real.sqrt c < b+c-(1-d)*(1+d-2*x) := by
    have hsq : (2*Real.sqrt b*Real.sqrt c)^2 = 4*b*c := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hc]
      ring
    nlinarith only [hsq,h,hn]
  rw [← lt_sub_iff_add_lt',Real.sqrt_lt' (sub_pos.mpr hx)]
  nlinarith only [hs,Real.sq_sqrt hb,Real.sq_sqrt hc]

private theorem quartic_gt {b c d x : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : x < d)
    (h : (b+c-(1-d)*(1+d-2*x))^2-4*b*c < 0) :
    d < x+Real.sqrt ((1-x)^2-(Real.sqrt b-Real.sqrt c)^2) := by
  have hs : b+c-(1-d)*(1+d-2*x) < 2*Real.sqrt b*Real.sqrt c := by
    have hsq : (2*Real.sqrt b*Real.sqrt c)^2 = 4*b*c := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hb,Real.sq_sqrt hc]
      ring
    nlinarith only [hsq,h,show 0 ≤ 2*Real.sqrt b*Real.sqrt c by positivity]
  rw [← sub_lt_iff_lt_add', Real.lt_sqrt (sub_nonneg.mpr hx.le)]
  nlinarith only [hs,Real.sq_sqrt hb,Real.sq_sqrt hc]

theorem quarter_lt_threeLimit : 1/4 < threeLimit := by
  unfold threeLimit
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem three_quarter_upper {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/4) :
    threeAt (1/4) r ≤ 9/10 := by
  unfold threeAt
  have h0 : 0 ≤ 1-1/4-r := by linarith
  rw [← Real.sqrt_sq h0]
  apply quartic (sq_nonneg _) (by nlinarith) (by linarith) (by nlinarith)
  have hc : 0 ≤ 4*(r-3/20)^2-18/5*(r-3/20)+153/100 := by
    nlinarith [sq_nonneg (r-3/20)]
  linarith only [mul_nonneg (sq_nonneg (r-3/20)) hc]

theorem three_quarter_attains : threeAt (1/4) (3/20) = 9/10 := by
  unfold threeAt
  rw [show (1/4:ℝ)^2-(3/20)^2=(1/5)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/5),
    show (1-3/20:ℝ)^2-(1-1/4-3/20-1/5)^2=(3/4)^2 by norm_num,
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3/4)]
  norm_num



/-- Two-level ceiling. The quartic centred at t is written as a strictly
positive constant, a square, and a square times a nonnegative quadratic. -/
theorem two_quarter_upper {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/4) :
    twoAt (1/4) r < 0.876170644453047144874385 := by
  let d : ℝ := 0.876170644453047144874385
  let t : ℝ := 0.093365633389335035188925
  let b := (1-1/4)*(1-1/4-t)
  let c := (1/4)^2-t^2
  let u := b+c-(1-d)*(1+d-t)
  let v := -3/4-2*t+(1-d)
  let c₀ := u^2-4*b*c
  let c₁ := 2*u*v-4*((-3/4)*c-2*t*b)
  let c₂ := v^2-2*u-4*((-3/4)*(-2*t)-b)
  let c₃ := -2*v-3
  have h0 : 0 < c₀ - (c₁/2)^2 := by
    unfold c₀ c₁ v u b c t d
    norm_num
  have h2 : 0 ≤ (r-t)^2+c₃*(r-t)+c₂-1 := by
    unfold c₂ c₃ v u b c t d
    linarith only [hu,sq_nonneg (r-0.093365633389335035188925)]
  unfold twoAt
  apply quartic_lt (by nlinarith) (by nlinarith) (by linarith)
  · nlinarith only [hr,hu,mul_nonneg hr (sub_nonneg.mpr hu)]
  calc
    0 < c₀ - (c₁/2)^2 + ((r-t)+c₁/2)^2 + (r-t)^2*((r-t)^2+c₃*(r-t)+c₂-1) :=
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h0 (sq_nonneg _))
        (mul_nonneg (sq_nonneg _) h2)
    _ = _ := by
      unfold c₀ c₁ c₂ c₃ v u b c d
      ring

theorem two_quarter_witness :
    0.876170644453047144874384 < twoAt (1/4) 0.093365633389335035188925 := by
  unfold twoAt
  apply quartic_gt <;> norm_num

end
end Light
end LightScalarQuarter

/-! ## 21. LightScalarResults -/
section LightScalarResults
/-!
Application-ready scalar conclusions under the energy cap. A global
maximizer need only be supplied through its defining order properties.
-/
namespace Light
noncomputable section

def atBest (f : ℝ → ℝ → ℝ) (e r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ e ∧ ∀ s, 0 ≤ s → s ≤ e → f e s ≤ f e r

theorem three_unique_best {e : ℝ} (he : 0 ≤ e) (hl : e < threeLimit) :
    ∃! r, atBest threeAt e r := three_max_unique he hl

theorem two_unique_best {e : ℝ} (he : 0 ≤ e) (hl : e < twoLimit) :
    ∃! r, atBest twoAt e r := two_max_unique he hl

theorem advantage_best {e r s : ℝ} (he : 0 < e) (hl : e < threeLimit)
    (hr : atBest twoAt e r) (hs : atBest threeAt e s) :
    twoAt e r < threeAt e s := by
  obtain ⟨t,ht,hte,ht'⟩ := strict_advantage he hl hr.1 hr.2.1
  exact ht'.trans_le (hs.2.2 t ht hte)

/-- Below the two-level threshold the optimal two-level design always beats
the unassisted baseline. No endpoint is a maximizer. -/
theorem two_best_interior {e r : ℝ} (he : 0 < e) (hl : e < twoLimit)
    (hr : atBest twoAt e r) :
    0 < r ∧ r < e ∧ twoAt e 0 < twoAt e r := by
  obtain ⟨t,ht,hte,himp⟩ := two_improves_zero he hl.le
  have hi := himp.trans_le (hr.2.2 t ht.le hte)
  have hu := hl.trans twoLimit_bounds.2
  let d := Real.sqrt (1-(1-2*e)^2)
  have h0 : twoAt e 0 = d := by
    have hz0 : 0 ≤ 1-e := by linarith
    unfold twoAt d
    rw [zero_div,zero_add,sub_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      sub_zero,Real.sqrt_sq he.le,← pow_two,Real.sqrt_sq hz0,one_pow]
    congr 2
    ring
  have hd : d^2 = 1-(1-2*e)^2 := Real.sq_sqrt (by nlinarith)
  have hd0 : 2*e < d := (Real.lt_sqrt (by linarith : 0 ≤ 2*e)).mpr (by nlinarith)
  have hd1 : d < 1 := by nlinarith [sq_pos_of_pos (show 0 < 1-2*e by linarith)]
  have hright : twoAt e e < d := by
    unfold twoAt
    rw [sub_self,Real.sqrt_zero,sub_zero,Real.sq_sqrt (mul_nonneg (by linarith) (by linarith)),
      ← lt_sub_iff_add_lt',Real.sqrt_lt' (show 0 < d-e/2 by linarith)]
    nlinarith [mul_pos he (show 0 < 2-2*e-d by linarith)]
  refine ⟨lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2.1 ?_,hi⟩
  · rintro h
    exact hi.ne (congrArg (twoAt e) h)
  · rintro h
    rw [h,h0] at hi
    exact (hi.trans hright).false

theorem three_best_interior {e r : ℝ} (he : 0 < e) (hl : e < threeLimit)
    (hr : atBest threeAt e r) :
    0 < r ∧ r < e ∧ threeAt e 0 < threeAt e r := by
  have hu := hl.trans threeLimit_bounds.2
  have hz : twoAt e 0 = threeAt e 0 := by
    unfold twoAt threeAt
    rw [zero_div,sub_zero,sub_zero,← pow_two,Real.sqrt_sq (show 0 ≤ 1-e by linarith)]
  obtain ⟨t,ht,hte,himp⟩ := strict_advantage he hl (le_refl 0) he.le
  rw [hz] at himp
  have hi := himp.trans_le (hr.2.2 t ht hte)
  let d := Real.sqrt (1-(1-2*e)^2)
  have h0 : threeAt e 0 = d := by
    unfold threeAt d
    rw [zero_add,sub_zero,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0),
      sub_zero,Real.sqrt_sq he.le,one_pow]
    congr 2
    ring
  have hd : d^2 = 1-(1-2*e)^2 := Real.sq_sqrt (by nlinarith)
  have hd0 : 2*e < d := (Real.lt_sqrt (by linarith : 0 ≤ 2*e)).mpr (by nlinarith)
  have hd1 : d < 1 := by nlinarith [sq_pos_of_pos (show 0 < 1-2*e by linarith)]
  have hright : threeAt e e < d := by
    unfold threeAt
    rw [sub_self,Real.sqrt_zero,sub_zero,← lt_sub_iff_add_lt',Real.sqrt_lt' (show 0 < d-e by linarith)]
    nlinarith [mul_pos he (show 0 < 1-d by linarith)]
  refine ⟨lt_of_le_of_ne hr.1 ?_,lt_of_le_of_ne hr.2.1 ?_,hi⟩
  · rintro h
    exact hi.ne (congrArg (threeAt e) h)
  · rintro h
    rw [h,h0] at hi
    exact (hi.trans hright).false

theorem three_quarter_best : atBest threeAt (1/4) (3/20) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro s hs hse
  rw [three_quarter_attains]
  exact three_quarter_upper hs hse

theorem three_quarter_unique {r : ℝ} (hr : atBest threeAt (1/4) r) : r = 3/20 :=
  (three_unique_best (by norm_num) quarter_lt_threeLimit).unique hr three_quarter_best

theorem three_quarter_success {r : ℝ} (hr : atBest threeAt (1/4) r) :
    (1+threeAt (1/4) r)/2 = 19/20 := by
  rw [three_quarter_unique hr,three_quarter_attains]
  norm_num

theorem two_quarter_success {r : ℝ} (hr : atBest twoAt (1/4) r) :
    0.938085322226523572437192 < (1+twoAt (1/4) r)/2 ∧
      (1+twoAt (1/4) r)/2 < 0.9380853222265235724371925 := by
  have hlo := two_quarter_witness.trans_le (hr.2.2 _ (by norm_num) (by norm_num))
  have hhi := two_quarter_upper hr.1 hr.2.1
  constructor <;> linarith only [hlo,hhi]

end
end Light
end LightScalarResults

/-! ## 22. LightMain -/
section LightMain
/-! A single small strategy dominates all finite competitors. -/
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Small (d : ℕ) := Game (Fin d) Unit (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 2))
def Game.success (h : Game B S O P E) : ℝ := (mass h.u + mass h.z) / 2
theorem Game.Valid.success_eq {h : Game B S O P E} {e : ℝ} (ok : h.Valid e) :
    h.success = (1+h.distance)/2 := by
  unfold success distance
  linarith [ok.oy]

def Universal (e d : ℝ) : Prop :=
  ∀ {B S O P E : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (g : Game B S O P E), g.Valid e → g.distance ≤ d
def Optimal3 (e d : ℝ) : Prop :=
  (∃ g : Small 3, g.Valid e ∧ g.distance = d) ∧ Universal e d
def ForTwo (e d : ℝ) : Prop :=
  ∀ {B S O P E : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (g : Game B S O P E), g.Valid e → Fintype.card B ≤ 2 → g.distance ≤ d
def Optimal2 (e d : ℝ) : Prop :=
  (∃ g : Small 2, g.Valid e ∧ g.distance = d) ∧ ForTwo e d

variable {e r : ℝ}
theorem optimum_three (he : 0 ≤ e) (hl : e ≤ threeLimit) (hr : atBest threeAt e r) :
    Optimal3 e (threeAt e r) := by
  refine ⟨(achieve3 he (hl.trans threeLimit_bounds.2.le) hr.1 hr.2.1).game, ?_⟩
  intro B S O P E _ _ _ _ _ _ _ g h
  obtain ⟨s,hs,hu,u⟩ := h.three_upper he hl
  exact u.trans (hr.2.2 s hs hu)

theorem plateau_three (h : threeLimit ≤ e) : Optimal3 e 1 := by
  obtain ⟨r,hr,hu,f⟩ := three_perfect
  obtain ⟨g,hg,sc⟩ := (achieve3 threeLimit_bounds.1.le threeLimit_bounds.2.le hr hu).game
  exact ⟨⟨g,hg.weaken h,sc.trans f⟩, fun _ h' => h'.trivial_bound⟩

theorem exists_three (he : 0 ≤ e) : ∃ d, Optimal3 e d := by
  rcases le_total e threeLimit with l|l
  · obtain ⟨r,hr⟩ := three_max e he
    exact ⟨_, optimum_three he l hr⟩
  · exact ⟨_,plateau_three l⟩


theorem optimum_two (he : 0 ≤ e) (hl : e ≤ twoLimit) (hr : atBest twoAt e r) :
    Optimal2 e (twoAt e r) := by
  refine ⟨(achieve2 he (hl.trans twoLimit_bounds.2.le) hr.1 hr.2.1).game, ?_⟩
  intro B S O P E _ _ _ _ _ _ _ g h dim
  obtain ⟨s,hs,hu,u⟩ := h.two_upper dim he hl
  exact u.trans (hr.2.2 s hs hu)

theorem plateau_two (h : twoLimit ≤ e) : Optimal2 e 1 := by
  obtain ⟨r,hr,hu,f⟩ := two_perfect
  obtain ⟨g,hg,sc⟩ := (achieve2 twoLimit_bounds.1.le twoLimit_bounds.2.le hr hu).game
  exact ⟨⟨g,hg.weaken h,sc.trans f⟩, fun _ h' _ => h'.trivial_bound⟩

theorem exists_two (he : 0 ≤ e) : ∃ d, Optimal2 e d := by
  rcases le_total e twoLimit with l|l
  · obtain ⟨r,hr⟩ := two_max e he
    exact ⟨_, optimum_two he l hr⟩
  · exact ⟨_,plateau_two l⟩
theorem three_level_conjecture (he : 0 ≤ e) :
    ∃ a : Small 3, a.Valid e ∧ ∀ {B S O P E : Type}
      [Fintype B] [Fintype S] [Fintype O] [Fintype P]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (g : Game B S O P E), g.Valid e → g.success ≤ a.success := by
  obtain ⟨d,⟨a,ha,rfl⟩,u⟩ := exists_three he
  refine ⟨a,ha,?_⟩
  intro B S O P E _ _ _ _ _ _ _ g h
  rw [h.success_eq, ha.success_eq]
  linarith [u g h]

theorem three_perfect_iff (he : 0 ≤ e) : Optimal3 e 1 ↔ threeLimit ≤ e := by
  refine ⟨?_,plateau_three⟩
  rintro ⟨⟨g,hg,hd⟩,_⟩
  by_contra! h
  obtain ⟨r,hr,hu,hb⟩ := hg.three_upper he h.le
  exact (hb.trans_lt (three_lt_one he h hr hu)).ne hd


theorem two_level_bound (he : 0 ≤ e) :
    ∃ a : Small 2, a.Valid e ∧ ∀ {B S O P E : Type}
      [Fintype B] [Fintype S] [Fintype O] [Fintype P]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (g : Game B S O P E), g.Valid e → Fintype.card B ≤ 2 → g.success ≤ a.success := by
  obtain ⟨d,⟨a,ha,rfl⟩,u⟩ := exists_two he
  refine ⟨a,ha,?_⟩
  intro B S O P E _ _ _ _ _ _ _ g h dim
  rw [h.success_eq, ha.success_eq]
  linarith [u g h dim]

theorem two_perfect_iff (he : 0 ≤ e) : Optimal2 e 1 ↔ twoLimit ≤ e := by
  refine ⟨?_,plateau_two⟩
  rintro ⟨⟨g,hg,hd⟩,_⟩
  by_contra! h
  obtain ⟨r,hr,hu,hb⟩ := hg.two_upper (by simp) he h.le
  exact (hb.trans_lt (two_lt_one he h hr hu)).ne hd
theorem exact_gap (he : 0 < e) (hl : e < twoLimit) :
    ∃ x y, Optimal2 e x ∧ Optimal3 e y ∧ x < y := by
  obtain ⟨r,hr⟩ := two_max e he.le
  rcases lt_or_ge e threeLimit with h|h
  · obtain ⟨s,hs⟩ := three_max e he.le
    exact ⟨_,_,optimum_two he.le hl.le hr,optimum_three he.le h.le hs,advantage_best he h hr hs⟩
  · exact ⟨_,_,optimum_two he.le hl.le hr,plateau_three h,two_lt_one he.le hl hr.1 hr.2.1⟩

theorem quarter_three : Optimal3 (1/4) (9/10) := by
  rw [← three_quarter_attains]
  exact optimum_three (by norm_num) quarter_lt_threeLimit.le three_quarter_best

theorem quarter_two : ∃ d, Optimal2 (1/4) d ∧
    0.938085322226523572437192 < (1+d)/2 ∧ (1+d)/2 < 0.9380853222265235724371925 := by
  obtain ⟨r,hr⟩ := two_max (1/4) (by norm_num)
  exact ⟨_, optimum_two (by norm_num) (quarter_lt_threeLimit.trans limit_order).le hr,
    two_quarter_success hr⟩

end
end Light
end LightMain

/-! ## 23. LightAttainIso -/
section LightAttainIso
/-! From the readout constraint to an isometry. The combined column map
uses the full dual, hence its range includes every column of both states.
Every vector in this range has an image fixed by its coefficients. The
same coefficients map to the output columns, with no choice of input label. -/

namespace Light
noncomputable section
open LinearMap
variable {I J E : Type} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Apply a column functional to every incoming amplitude. -/
def column (x : I → E) (p : StrongDual ℂ E) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => p (x i))

/-- The span of all input columns is the range of this linear map. -/
def columns (x y : I → E) : StrongDual ℂ E × StrongDual ℂ E →ₗ[ℂ] EuclideanSpace ℂ I where
  toFun p := column x p.1 + column y p.2
  map_add' := by
    intro p q
    ext i
    simp [column]
    abel
  map_smul' := by
    intro c p
    ext i
    simp [column]

variable [FiniteDimensional ℂ E]
variable {x y : I → E} {a b : J → E}

omit [FiniteDimensional ℂ E] in
private theorem col_inner [CompleteSpace E] (x y : I → E) (p q : StrongDual ℂ E) :
    inner ℂ (column x p) (column y q) =
    corr x y (q.toLinearMap.smulRight ((InnerProductSpace.toDual ℂ E).symm p)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  unfold corr
  apply Finset.sum_congr rfl
  intro i _
  change q (y i) * star (p (x i)) =
    inner ℂ (x i) ((q (y i)) • ((InnerProductSpace.toDual ℂ E).symm p))
  rw [inner_smul_right, ← inner_conj_symm]
  simp

/-- Every environment-column overlap is preserved across the readout. -/
theorem Same.column_inner (h : Same x y a b) (p q : StrongDual ℂ E) :
    inner ℂ (column x p) (column y q) = inner ℂ (column a p) (column b q) := by
  let _ := FiniteDimensional.completeSpace ℂ E
  rw [col_inner, col_inner, h]

theorem Readout.preserves_norm (h : Readout x y a b) (p : StrongDual ℂ E × StrongDual ℂ E) :
    ‖columns x y p‖ = ‖columns a b p‖ := by
  have heq : inner ℂ (columns x y p) (columns x y p) =
      inner ℂ (columns a b p) (columns a b p) := by
    change inner ℂ (column x p.1 + column y p.2) (column x p.1 + column y p.2) =
      inner ℂ (column a p.1 + column b p.2) (column a p.1 + column b p.2)
    rw [inner_add_left, inner_add_left, inner_add_right, inner_add_right,
        inner_add_right, inner_add_right,
        h.xx.column_inner, h.xy.column_inner, h.yx.column_inner, h.yy.column_inner]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), heq])

private theorem range_isometry {U H K : Type} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A : U →ₗ[ℂ] H) (B : U →ₗ[ℂ] K) (h : ∀ p, ‖A p‖ = ‖B p‖) :
    ∃ V : A.range →ₗᵢ[ℂ] K, ∀ p, V (A.rangeRestrict p) = B p := by
  have hsurj : A.rangeRestrict.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y,u,rfl⟩
    exact ⟨u,rfl⟩
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict hsurj
  have hAR (t : A.range) : A (R t) = (t : H) := congrArg Subtype.val (LinearMap.congr_fun hR t)
  refine ⟨⟨B.comp R,?_⟩,?_⟩
  · intro t
    change ‖B (R t)‖ = ‖(t : H)‖
    rw [← h, hAR]
  · intro p
    change B (R (A.rangeRestrict p)) = B p
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, ← h, map_sub, hAR]
    simp

/-- One isometry, on the entire input-column span of both labels at once.
No invertibility or independence of those columns is assumed. -/
theorem Readout.isometry (h : Readout x y a b) :
    ∃ V : (columns x y).range →ₗᵢ[ℂ] EuclideanSpace ℂ J,
      ∀ p, V ((columns x y).rangeRestrict p) = columns a b p :=
  range_isometry _ _ h.preserves_norm

/-- Append zero-amplitude or auxiliary receiver modes. -/
def packed (u : EuclideanSpace ℂ J) (v : EuclideanSpace ℂ I) :
    EuclideanSpace ℂ (J ⊕ I) :=
  WithLp.toLp 2 (Sum.elim (fun i => u i) (fun j => v j))

private theorem packed_norm (u : EuclideanSpace ℂ J) (v : EuclideanSpace ℂ I) :
    ‖packed u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, packed, Fintype.sum_sum_type]

/-- A genuine common isometry on the entire receiver space. Orthogonal
directions not occupied by either signal are routed into extra coordinates
that have zero amplitude for both states. They can be assigned to either bin. -/
theorem Readout.full_isometry (h : Readout x y a b) :
    ∃ V : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ (J ⊕ I),
      ∀ p, V (columns x y p) = packed (columns a b p) (0 : EuclideanSpace ℂ I) := by
  obtain ⟨U,hU⟩ := h.isometry
  let K := (columns x y).range
  let P := K.orthogonalProjectionOnto
  let Q := K.orthogonal.starProjection
  let T : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ (J ⊕ I) := {
    toFun := fun z => packed (U (P z)) (Q z)
    map_add' := by
      intro v w
      ext i
      cases i <;> simp [packed]
    map_smul' := by
      intro c v
      ext i
      cases i <;> simp [packed] }
  refine ⟨⟨T,?_⟩,?_⟩
  · intro v
    change ‖packed (U (P v)) (Q v)‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [packed_norm, LinearIsometry.norm_map]
    exact (Submodule.norm_sq_eq_add_norm_sq_projection v K).symm
  · intro p
    have hm : columns x y p ∈ K := ⟨p,rfl⟩
    have hp : P (columns x y p) = (columns x y).rangeRestrict p :=
      Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hm)
    have hq : Q (columns x y p) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero hm
    change packed (U (P (columns x y p))) (Q (columns x y p)) = _
    rw [hp,hU,hq]

private theorem corr_basis (x y : I → E) (L : E →ₗ[ℂ] E) :
    corr x y L = ∑ i, inner ℂ
      (column x (InnerProductSpace.toDualMap ℂ E (stdOrthonormalBasis ℂ E i)))
      (column y (InnerProductSpace.toDualMap ℂ E (LinearMap.adjoint L (stdOrthonormalBasis ℂ E i)))) := by
  let b := stdOrthonormalBasis ℂ E
  simp only [corr, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← b.sum_inner_mul_inner (x j) (L (y j))]
  apply Finset.sum_congr rfl
  intro i _
  change _ = inner ℂ (LinearMap.adjoint L (b i)) (y j) * star (inner ℂ (b i) (x j))
  rw [LinearMap.adjoint_inner_left, mul_comm]
  simp

/-- Conversely an isometry preserving two families of columns preserves
all moments of the environment. -/
theorem Same.of_column_isometry
    (V : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (hx : ∀ p, V (column x p) = column a p) (hy : ∀ q, V (column y q) = column b q) :
    Same x y a b := by
  intro L
  rw [corr_basis,corr_basis]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hx, ← hy, LinearIsometry.inner_map_map]

theorem Readout.of_isometry
    (V : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (h : ∀ p, V (columns x y p) = columns a b p) : Readout x y a b := by
  have hz {K : Type} [Fintype K] (z : K → E) : column z 0 = 0 := by ext; simp [column]
  have hx (p : StrongDual ℂ E) : V (column x p) = column a p := by
    have ht := h (p,0)
    change V (column x p + column y 0) = column a p + column b 0 at ht
    simpa only [hz, add_zero] using ht
  have hy (q : StrongDual ℂ E) : V (column y q) = column b q := by
    have ht := h (0,q)
    change V (column x 0 + column y q) = column a 0 + column b q at ht
    simpa only [hz, zero_add] using ht
  exact ⟨Same.of_column_isometry V hx hx, Same.of_column_isometry V hy hy,
    Same.of_column_isometry V hx hy, Same.of_column_isometry V hy hx⟩

end
end Light
end LightAttainIso

/-! ## 24. LightLaws -/
section LightLaws
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Y : Type}

def Criterion (e r : ℝ) (P Q : J → ℝ) : Prop :=
  (∀ j, 0 ≤ P j) ∧ (∀ j, 0 ≤ Q j) ∧ (∑ j, P j) = 1 ∧ (∑ j, Q j) = 1 ∧
  ∃ p q : J → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ P j) ∧ (∀ j, 0 ≤ q j ∧ q j ≤ Q j) ∧
    (∑ j, p j) = 1-r ∧ (∑ j, q j) = 1-r ∧
    1-e-r-Real.sqrt (e^2-r^2) ≤ ∑ j, Real.sqrt (p j*q j)

def Realize (B S E : Type) [Fintype B] [Fintype S] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (e : ℝ) (P Q : Y → J → ℝ) : Prop :=
  ∃ (x y : B → E) (a b : S × B → E),
    mass x + mass a = 1 ∧ mass y + mass b = 1 ∧ mass a ≤ e ∧ mass b ≤ e ∧
    (∀ i j, Game.marginal x a i j = Game.marginal y b i j) ∧
    ∀ t : Y, ∃ (O : Type) (_inst : Fintype O) (U V : J × O → E),
      Readout (joinR x a) (joinR y b) U V ∧
      (∀ j, P t j = ∑ k, ‖U (j,k)‖^2) ∧ (∀ j, Q t j = ∑ k, ‖V (j,k)‖^2)

end
end Light
end LightLaws

/-! ## 25. LightRetain -/
section LightRetain
/-!
Retaining two lists of outcome masses with a lower bound on
their classical overlap. No individual coordinate is ever a divisor.
-/
namespace Light
noncomputable section

variable {J : Type} [Fintype J]

theorem sum_sqrt_product (p q : J → ℝ) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    ∑ j, Real.sqrt (p j*q j) ≤ Real.sqrt ((∑ j, p j)*(∑ j, q j)) := by
  rw [Real.sqrt_mul (Finset.sum_nonneg (fun j _ => hp j))]
  simpa only [Real.sqrt_mul (hp _)] using Real.sum_sqrt_mul_sqrt_le Finset.univ hp hq

/-- Interpolate a common floor and a list to obtain any intermediate mass. -/
private theorem fill_floor (P L : J → ℝ) (hL : ∀ j, L j ≤ P j)
    (t : ℝ) (hl : (∑ j, L j) ≤ t) (hu : t ≤ ∑ j, P j) :
    ∃ p : J → ℝ, (∀ j, L j ≤ p j ∧ p j ≤ P j) ∧ ∑ j, p j = t := by
  rcases hl.eq_or_lt with heq|hlt
  · exact ⟨L, fun j => ⟨le_rfl,hL j⟩,heq⟩
  have hd : 0 < (∑ j, P j)-(∑ j, L j) := sub_pos.mpr (hlt.trans_le hu)
  let u := (t-(∑ j, L j))/((∑ j, P j)-(∑ j, L j))
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) hd.le
  have hu1 : u ≤ 1 := (div_le_one hd).mpr (sub_le_sub_right hu _)
  refine ⟨fun j => L j+u*(P j-L j), ?_,?_⟩
  · intro j
    have hj := sub_nonneg.mpr (hL j)
    exact ⟨le_add_of_nonneg_right (mul_nonneg hu0 hj),by
      linarith only [mul_le_mul_of_nonneg_right hu1 hj]⟩
  · rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib]
    unfold u
    rw [div_mul_cancel₀ _ hd.ne',add_sub_cancel]

private theorem retained_product {P Q p q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : min P Q ≤ p ∧ p ≤ P) (hq : min P Q ≤ q ∧ q ≤ Q) :
    P*Q ≤ Real.sqrt (p*q)*(Real.sqrt (p*q)+(P-p+(Q-q))) := by
  have hmin := le_min hP hQ
  have hpq := mul_nonneg (hmin.trans hp.1) (hmin.trans hq.1)
  have hsq := Real.sq_sqrt hpq
  have hm : min P Q ≤ Real.sqrt (p*q) :=
    Real.le_sqrt_of_sq_le (by rw [sq];exact mul_le_mul hp.1 hq.1 hmin (hmin.trans hp.1))
  rcases le_total P Q with h|h
  · rw [min_eq_left h] at hp hq hm
    have heq := le_antisymm hp.2 hp.1
    subst p
    nlinarith only [hsq,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hq.2)]
  · rw [min_eq_right h] at hp hq hm
    have heq := le_antisymm hq.2 hq.1
    subst q
    nlinarith only [hsq,mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hp.2)]

private theorem overlap_growth {s t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) (hst : t ≤ s) :
    Real.sqrt (t*(t+d)) + (s-t) ≤ Real.sqrt (s*(s+d)) := by
  have hu : Real.sqrt (t*(t+d)) ≤ t+d/2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith [sq_nonneg d]⟩
  apply Real.le_sqrt_of_sq_le
  nlinarith only [Real.sq_sqrt (mul_nonneg ht (add_nonneg ht hd)),
    mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hst)]


/-- B8. Retain overlap by trimming only the larger side of each outcome
whenever the readily available common mass is insufficient. -/
theorem retain {J : Type} [Fintype J] (P Q : J → ℝ)
    (hp : ∀ j, 0 ≤ P j) (hq : ∀ j, 0 ≤ Q j)
    (S a b c : ℝ) (hs : 0 ≤ S) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hP : S + a ≤ ∑ j, P j) (hQ : S + b ≤ ∑ j, Q j)
    (h : Real.sqrt (S*(S+a+b)) - c ≤ ∑ j, Real.sqrt (P j*Q j)) :
    ∃ p q : J → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ P j) ∧ (∀ j, 0 ≤ q j ∧ q j ≤ Q j) ∧
      (∑ j, p j) = (∑ j, P j) - a ∧ (∑ j, q j) = (∑ j, Q j) - b ∧
        S - c ≤ ∑ j, Real.sqrt (p j*q j) := by
  let L : J → ℝ := fun j => min (P j) (Q j)
  have hL : ∀ j, 0 ≤ L j := fun j => le_min (hp j) (hq j)
  have hLP : ∀ j, L j ≤ P j := fun _ => min_le_left _ _
  have hLQ : ∀ j, L j ≤ Q j := fun _ => min_le_right _ _
  by_cases hcase : S ≤ ∑ j, L j
  · obtain ⟨u,hu,hus⟩ := fill_floor L (fun _ => 0) hL S (by simpa) hcase
    obtain ⟨p,hp',hps⟩ := fill_floor P u (fun j => (hu j).2.trans (hLP j))
      ((∑ j, P j)-a) (by linarith) (by linarith)
    obtain ⟨q,hq',hqs⟩ := fill_floor Q u (fun j => (hu j).2.trans (hLQ j))
      ((∑ j, Q j)-b) (by linarith) (by linarith)
    refine ⟨p,q,fun j => ⟨(hu j).1.trans (hp' j).1,(hp' j).2⟩,
      fun j => ⟨(hu j).1.trans (hq' j).1,(hq' j).2⟩,hps,hqs,?_⟩
    apply le_trans (show S-c ≤ ∑ j, u j by linarith)
    refine Finset.sum_le_sum fun j _ => Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul (hp' j).1 (hq' j).1 (hu j).1 ((hu j).1.trans (hp' j).1)
  obtain ⟨p,hp',hps⟩ := fill_floor P L hLP ((∑ j, P j)-a) (by linarith) (by linarith)
  obtain ⟨q,hq',hqs⟩ := fill_floor Q L hLQ ((∑ j, Q j)-b) (by linarith) (by linarith)
  refine ⟨p,q,fun j => ⟨(hL j).trans (hp' j).1,(hp' j).2⟩,
    fun j => ⟨(hL j).trans (hq' j).1,(hq' j).2⟩,hps,hqs,?_⟩
  let H := fun j => Real.sqrt (p j*q j)
  let D := fun j => P j-p j+(Q j-q j)
  have hh : ∀ j, 0 ≤ H j := fun _ => Real.sqrt_nonneg _
  have hd : ∀ j, 0 ≤ D j := fun j =>
    add_nonneg (sub_nonneg.mpr (hp' j).2) (sub_nonneg.mpr (hq' j).2)
  have hds : ∑ j, D j = a+b := by
    unfold D
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,hps,hqs]
    ring
  have htop : (∑ j, Real.sqrt (P j*Q j)) ≤
      Real.sqrt ((∑ j, H j)*((∑ j, H j)+(a+b))) := by
    calc
      _ ≤ ∑ j, Real.sqrt (H j*(H j+D j)) := Finset.sum_le_sum fun j _ =>
          Real.sqrt_le_sqrt (retained_product (hp j) (hq j) (hp' j) (hq' j))
      _ ≤ Real.sqrt ((∑ j, H j) * (∑ j, (H j+D j))) :=
        sum_sqrt_product H (fun j => H j + D j) hh (fun j => add_nonneg (hh j) (hd j))
      _ = _ := by rw [Finset.sum_add_distrib,hds]
  change S-c ≤ ∑ j, H j
  rcases le_total (∑ j, H j) S with hle|hle
  · have hbound := overlap_growth (Finset.sum_nonneg (fun j _ => hh j)) (add_nonneg ha hb) hle
    rw [add_assoc S a b] at h
    linarith only [hbound,h,htop]
  exact (sub_le_self _ hc).trans hle

end
end Light
end LightRetain

/-! ## 26. LightProject -/
section LightProject
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Laws

def budget (p : StrongDual ℂ E) (x : I → E) := ∑ i, ‖p (x i)‖^2
def amplitude (p q : StrongDual ℂ E) (x y : I → E) :=
  ∑ i, star (p (x i)) * q (y i)
def price (p q : StrongDual ℂ E) (x y : I → E) := ∑ i, ‖p (x i)‖*‖q (y i)‖
def weights (p : StrongDual ℂ E) (U : J × O → E) (j : J) :=
  ∑ k, ‖p (U (j,k))‖^2
theorem amp_column (p q : StrongDual ℂ E) (x y : I → E) :
    amplitude p q x y = inner ℂ (column x p) (column y q) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem amp_self (p : StrongDual ℂ E) (x : I → E) :
    amplitude p p x x = ↑(budget p x) := by
  simp only [amplitude, budget, Complex.ofReal_sum, Complex.star_def,
    Complex.conj_mul', Complex.ofReal_pow]
theorem amp_join (p q : StrongDual ℂ E) (x y : I → E) (a b : J → E) :
    amplitude p q (joinR x a) (joinR y b) = amplitude p q x y + amplitude p q a b := by
  simp [amplitude,joinR,Fintype.sum_sum_type]
theorem amp_bound (p q : StrongDual ℂ E) (x y : I → E) :
    ‖amplitude p q x y‖ ≤ price p q x y := by
  apply le_trans (norm_sum_le _ _)
  simp [price]
theorem cs (x y : I → ℝ) :
    ∑ i, x i * y i ≤ Real.sqrt ((∑ i, x i^2)*(∑ i, y i^2)) :=
  Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem price_read (p q : StrongDual ℂ E) (U V : J × O → E) :
    price p q U V ≤ ∑ j, Real.sqrt (weights p U j * weights q V j) := by
  unfold price
  rw [Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun j _ => cs (fun k => ‖p (U (j,k))‖) (fun k => ‖q (V (j,k))‖)

variable [FiniteDimensional ℂ E]

theorem wt_sum (p : StrongDual ℂ E) {x : B → E} {a : I → E} {U : J × O → E}
    (h : Same (joinR x a) (joinR x a) U U) :
    (∑ j, weights p U j) = budget p x + budget p a := by
  have k := h.column_inner p p
  rw [← amp_column,← amp_column,amp_join,amp_self,amp_self,amp_self,← Complex.ofReal_add,
    Complex.ofReal_inj] at k
  rw [k]
  simp [budget,weights,Fintype.sum_prod_type]

theorem wt_overlap (p q : StrongDual ℂ E) {x y : B → E} {a b : I → E} {U V : J × O → E}
    (h : Same (joinR x a) (joinR y b) U V) :
    ‖amplitude p q x y‖ - price p q a b ≤
      ∑ j, Real.sqrt (weights p U j * weights q V j) := by
  have k := h.column_inner p q
  rw [← amp_column,← amp_column,amp_join] at k
  have t := norm_sub_le (amplitude p q U V) (amplitude p q a b)
  rw [← k,add_sub_cancel_right,k] at t
  linarith [amp_bound p q a b, (amp_bound p q U V).trans (price_read p q U V)]

end Laws
end
end Light
end LightProject

/-! ## 27. LightWeights -/
section LightWeights
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Laws
open Game
def common (p q : StrongDual ℂ E) (x y : B → E) :=
  ∑ i, if 0 ≤ difference x y i then ‖q (y i)‖^2 else ‖p (x i)‖^2
def large (p q : StrongDual ℂ E) (x y : B → E) :=
  ∑ i, if 0 ≤ difference x y i then ‖p (x i)‖^2 else ‖q (y i)‖^2

/-- Signed coordinate relation in the two sign sectors. -/
structure Related (p q : StrongDual ℂ E) (x y : B → E) (s : ℝ) : Prop where
  bound : |s| ≤ 1
  pos : ∀ i, 0 ≤ difference x y i → q (y i) = (s:ℂ)*p (x i)
  neg : ∀ i, difference x y i < 0 → p (x i) = (s:ℂ)*q (y i)

variable {p q : StrongDual ℂ E} {x y : B → E} {s : ℝ}
theorem Related.parts (h : Related p q x y s) :
    0 ≤ common p q x y ∧ common p q x y ≤ budget p x ∧ common p q x y ≤ budget q y ∧
    ‖amplitude p q x y‖^2 = common p q x y * (budget p x + budget q y - common p q x y) := by
  have sq (v : ℂ) : ‖(s:ℂ)*v‖^2 = s^2*‖v‖^2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hle : s^2 ≤ 1 := by nlinarith [(abs_le.mp h.bound).1,(abs_le.mp h.bound).2]
  have e1 : common p q x y = s^2 * large p q x y := by
    unfold common large
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rename_i hi; rw [h.pos i hi,sq]
    · rename_i hi; rw [h.neg i (lt_of_not_ge hi),sq]
  have e2 : budget p x + budget q y - common p q x y = large p q x y := by
    simp only [budget,common,large,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> ring
  have e3 : amplitude p q x y = (s:ℂ)*large p q x y := by
    simp only [amplitude,large,Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rename_i hi
      rw [h.pos i hi,Complex.star_def, mul_left_comm,Complex.conj_mul',Complex.ofReal_pow]
    · rename_i hi
      rw [h.neg i (lt_of_not_ge hi),star_mul,Complex.star_def,Complex.conj_ofReal,
        mul_assoc,mul_left_comm, Complex.conj_mul',Complex.ofReal_pow]
  refine ⟨?_,?_,?_,?_⟩
  · unfold common
    exact Finset.sum_nonneg fun i _ => by split <;> positivity
  · unfold common budget
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · rename_i hi; rw [h.pos i hi,sq]; nlinarith [sq_nonneg ‖p (x i)‖]
    · exact le_rfl
  · unfold common budget
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · rename_i hi; rw [h.neg i (lt_of_not_ge hi),sq]; nlinarith [sq_nonneg ‖q (y i)‖]
  · rw [e2,e1,e3,sq,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
variable [FiniteDimensional ℂ E]

theorem Related.retain_one (h : Related p q x y s)
    {a b : I → E} {U V : J × O → E} (ho : Readout (joinR x a) (joinR y b) U V) :
    ∃ f g : J → ℝ,
      (∀ j, 0 ≤ f j ∧ f j ≤ weights p U j) ∧
      (∀ j, 0 ≤ g j ∧ g j ≤ weights q V j) ∧
      (∑ j, f j) = common p q x y + budget p a ∧
      (∑ j, g j) = common p q x y + budget q b ∧
      common p q x y - price p q a b ≤ ∑ j, Real.sqrt (f j*g j) := by
  obtain ⟨hs,hp,hq,hc⟩ := h.parts
  have hu := wt_sum p ho.xx
  have hv := wt_sum q ho.yy
  have ha : 0 ≤ budget p a := by unfold budget; positivity
  have hb : 0 ≤ budget q b := by unfold budget; positivity
  have t := wt_overlap p q ho.xy
  have ht : Real.sqrt (common p q x y * (common p q x y +
      (budget p x - common p q x y) + (budget q y - common p q x y))) =
        ‖amplitude p q x y‖ := by
    rw [show common p q x y + (budget p x - common p q x y) + (budget q y - common p q x y) =
      budget p x + budget q y - common p q x y by ring, ← hc, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨f,g,pf,pg,fs,gs,bound⟩ := retain (weights p U) (weights q V)
    (fun j => by unfold weights; positivity) (fun j => by unfold weights; positivity)
    _ _ _ (price p q a b) hs (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)
    (by unfold price; positivity) (by linarith) (by linarith) (by rw [ht]; exact t)
  exact ⟨f,g,pf,pg,by linarith,by linarith,bound⟩
end Laws
end
end Light
end LightWeights

/-! ## 28. LightFrame -/
section LightFrame
/-!
# Simultaneous Parseval frames for a contraction and its adjoint

A self-adjoint dilation on the direct sum avoids any requirement that
the original map be invertible. Its two families of coordinates are
Parseval frames with real signed multipliers, not necessarily bases.
-/
noncomputable section
namespace Light
open LinearMap
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private abbrev TwoCopies (E : Type) := PiLp 2 (fun _ : Fin 2 => E)

private def offDiagonal (W : E →ₗ[ℂ] E) : TwoCopies E →ₗ[ℂ] TwoCopies E where
  toFun v := WithLp.toLp 2 ![adjoint W (v 1), W (v 0)]
  map_add' u v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  map_smul' k v := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp

private theorem offDiagonal_symm (W : E →ₗ[ℂ] E) : (offDiagonal W).IsSymmetric := by
  intro u v
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  change inner ℂ (adjoint W (u 1)) (v 0) + inner ℂ (W (u 0)) (v 1) =
    inner ℂ (u 0) (adjoint W (v 1)) + inner ℂ (u 1) (W (v 0))
  rw [adjoint_inner_left, adjoint_inner_right, add_comm]

private theorem offDiagonal_contract (W : E →ₗ[ℂ] E) (hW : ∀ x, ‖W x‖ ≤ 1 * ‖x‖)
    (v : TwoCopies E) : ‖offDiagonal W v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
  change ‖adjoint W (v 1)‖^2 + ‖W (v 0)‖^2 ≤ ‖v 0‖^2 + ‖v 1‖^2
  rw [add_comm]
  exact add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa using hW (v 0)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa using adjoint_norm_le W hW (v 1)) 2)

/-- The signed multipliers of the two frames are bounded by one.
Equalities of sums hold even for empty or linearly dependent input lists. -/
theorem frame (W : E →ₗ[ℂ] E) (hW : ∀ x, ‖W x‖ ≤ 1 * ‖x‖) :
    ∃ (n : ℕ) (p q : Fin n → StrongDual ℂ E) (s : Fin n → ℝ),
      (∀ i, |s i| ≤ 1) ∧
      (∀ i x, q i (W x) = (s i : ℂ) * p i x) ∧
      (∀ i y, p i (adjoint W y) = (s i : ℂ) * q i y) ∧
      (∀ x, (∑ i, ‖p i x‖^2) = ‖x‖^2) ∧ (∀ y, (∑ i, ‖q i y‖^2) = ‖y‖^2) := by
  let n := Module.finrank ℂ (TwoCopies E)
  let h := offDiagonal_symm W
  let b := h.eigenvectorBasis (show Module.finrank ℂ (TwoCopies E) = n from rfl)
  let s := h.eigenvalues (show Module.finrank ℂ (TwoCopies E) = n from rfl)
  have hEig (i : Fin n) : offDiagonal W (b i) = (s i : ℂ) • b i :=
    h.apply_eigenvectorBasis rfl i
  refine ⟨n, fun i => innerSL ℂ (b i 0), fun i => innerSL ℂ (b i 1), s, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := offDiagonal_contract W hW (b i)
    rw [hEig, norm_smul, Complex.norm_real, Real.norm_eq_abs, b.norm_eq_one, mul_one] at hi
    exact hi
  · intro i x
    have hi : adjoint W (b i 1) = (s i : ℂ) • b i 0 :=
      congrArg (fun v : TwoCopies E => v 0) (hEig i)
    change inner ℂ (b i 1) (W x) = (s i : ℂ) * inner ℂ (b i 0) x
    rw [← adjoint_inner_left, hi, inner_smul_left, Complex.conj_ofReal]
  · intro i y
    have hi : W (b i 0) = (s i : ℂ) • b i 1 :=
      congrArg (fun v : TwoCopies E => v 1) (hEig i)
    change inner ℂ (b i 0) (adjoint W y) = (s i : ℂ) * inner ℂ (b i 1) y
    rw [adjoint_inner_right, hi, inner_smul_left, Complex.conj_ofReal]
  · intro x
    change (∑ i, ‖inner ℂ (b i 0) x‖^2) = ‖x‖^2
    have hi := b.sum_sq_norm_inner_right (WithLp.toLp 2 ![x,0])
    simpa [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] using hi
  · intro y
    change (∑ i, ‖inner ℂ (b i 1) y‖^2) = ‖y‖^2
    have hi := b.sum_sq_norm_inner_right (WithLp.toLp 2 ![0,y])
    simpa [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] using hi

end Light
end
end LightFrame

/-! ## 29. LightLawPad -/
section LightLawPad
/-!
# One normalised preparation for all readout settings

First pad each message with its own amplitude pair, then diagonalise once,
before any setting is chosen. The two copies of each readout share the
same outcome labels, so every probability is preserved separately.
-/
namespace Light
open Game Game.Padding
noncomputable section
variable {B S E Y J O : Type} [Fintype B] [Fintype S] [Fintype J] [Fintype O]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private def padOutput (c s : ℝ) (U : J × O → E) (p : J × (O ⊕ O)) :=
  doubled c s (fun k => U (p.1,k)) p.2

private theorem padOutput_corr (c s d t : ℝ) (U V : J × O → E) (L : E →ₗ[ℂ] E) :
    corr (padOutput c s U) (padOutput d t V) L =
      ((c : ℂ) * d + (s : ℂ) * t) * corr U V L := by
  unfold corr
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ =>
    corr_doubled c s d t (fun k => U (j,k)) (fun k => V (j,k)) L

private theorem padOutput_same [DecidableEq B]
    {x y : B → E} {a b : S × B → E} {U V : J × O → E}
    (R : Matrix.unitaryGroup B ℂ) (c s d t : ℝ)
    (h : Same (joinR x a) (joinR y b) U V) :
    Same (joinR (changeBasis R (scaled c x)) (changeExcited R (excited c s x a)))
      (joinR (changeBasis R (scaled d y)) (changeExcited R (excited d t y b)))
      (padOutput c s U) (padOutput d t V) := by
  intro L
  have h' := h L
  rw [corr_join] at h'
  rw [corr_join, corr_changeBasis, corr_changeExcited, padOutput_corr, corr_excited,
      corr_scaled, corr_scaled, corr_scaled, corr_scaled]
  linear_combination ((c : ℂ) * d + (s : ℂ) * t) * h'

private theorem norm_cost [DecidableEq B] {c s e : ℝ} (x : B → E) (a : S × B → E)
    (R : Matrix.unitaryGroup B ℂ) (hc : c^2 + s^2 = 1) (hcx : c^2 * mass x = 1-e)
    (hn : mass x + mass a = 1) :
    mass (changeBasis R (scaled c x)) + mass (changeExcited R (excited c s x a)) = 1 ∧
    mass (changeExcited R (excited c s x a)) = e := by
  rw [Same.mass_eq (corr_changeBasis R _ _), Same.mass_eq (corr_changeExcited R _ _),
      mass_scaled, hcx, Padding.mass_eq x a hc hcx hn, sub_add_cancel]
  exact ⟨rfl,rfl⟩

/-- Saturate both costs and diagonalise the vacuum difference with the
receiver alphabet fixed, preserving the entire family of alternative
readouts. No finiteness or nonemptiness of the setting type is required. -/
theorem Realize.normalize {e : ℝ} {P Q : Y → J → ℝ}
    (h : Realize B S E e P Q) (he : e < 1) :
    ∃ (T : Type) (_inst : Fintype T) (x y : B → E) (a b : T × B → E),
      mass x + mass a = 1 ∧ mass y + mass b = 1 ∧ mass a = e ∧ mass b = e ∧
      (∀ i j, Game.marginal x a i j = Game.marginal y b i j) ∧ Game.Diag x y ∧
      ∀ t : Y, ∃ (O : Type) (_inst : Fintype O) (U V : J × O → E),
        Readout (joinR x a) (joinR y b) U V ∧
        (∀ j, P t j = ∑ k, ‖U (j,k)‖^2) ∧ (∀ j, Q t j = ∑ k, ‖V (j,k)‖^2) := by
  classical
  obtain ⟨x,y,a,b,hnx,hny,ha,hb,hm,hout⟩ := h
  obtain ⟨c,s,hc,hcx⟩ := coefficients x a e he hnx ha
  obtain ⟨d,t,hd,hdy⟩ := coefficients y b e he hny hb
  obtain ⟨R, hR⟩ := Lgram_diagonal (scaled c x) (scaled d y)
  obtain ⟨hx',ha'⟩ := norm_cost x a R hc hcx hnx
  obtain ⟨hy',hb'⟩ := norm_cost y b R hd hdy hny
  refine ⟨S ⊕ Unit ⊕ S, inferInstance, changeBasis R (scaled c x), changeBasis R (scaled d y),
    changeExcited R (excited c s x a), changeExcited R (excited d t y b),
    hx', hy', ha', hb', ?_, hR, ?_⟩
  · have hc' : marginalMat (scaled c x) (excited c s x a) =
        marginalMat (scaled d y) (excited d t y b) := by
      ext i j
      rw [marginalMat_apply, marginalMat_apply, marginal_eq hc, marginal_eq hd, hm]
    intro i j
    rw [← marginalMat_apply, ← marginalMat_apply, marginalMat_change, marginalMat_change, hc']
  · intro r
    obtain ⟨O, inst, U, V, hread, hp, hq⟩ := hout r
    refine ⟨O ⊕ O, inferInstance, padOutput c s U, padOutput d t V,
      ⟨padOutput_same R c s c s hread.xx, padOutput_same R d t d t hread.yy,
       padOutput_same R c s d t hread.xy, padOutput_same R d t c s hread.yx⟩, ?_, ?_⟩
    · exact fun j => (hp j).trans (mass_doubled hc (fun k => U (j,k))).symm
    · exact fun j => (hq j).trans (mass_doubled hd (fun k => V (j,k))).symm

end
end Light
end LightLawPad

/-! ## 30. LightCombine -/
section LightCombine
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Laws
open Game

def Balanced (p : I → StrongDual ℂ E) : Prop := ∀ x, (∑ i, ‖p i x‖^2) = ‖x‖^2
variable {p q : I → StrongDual ℂ E}

theorem Balanced.budget_sum (hp : Balanced p) (x : B → E) :
    ∑ i, budget (p i) x = mass x := by
  unfold budget mass
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => hp _

omit [Fintype J] in
theorem Balanced.weights_sum (hp : Balanced p) (U : J × O → E) (j : J) :
    ∑ i, weights (p i) U j = ∑ k, ‖U (j,k)‖^2 := by
  unfold weights
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => hp _

theorem price_sum (hp : Balanced p) (hq : Balanced q) (a b : S → E) :
    ∑ i, price (p i) (q i) a b ≤ ∑ j, ‖a j‖*‖b j‖ := by
  unfold price
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have t := cs (fun i => ‖p i (a j)‖) (fun i => ‖q i (b j)‖)
  rw [hp _, hq _, ← mul_pow, Real.sqrt_sq (by positivity)] at t
  exact t

theorem common_sum (hp : Balanced p) (hq : Balanced q) (x y : B → E) :
    ∑ i, common (p i) (q i) x y = (mass x+mass y)/2-radius x y := by
  unfold common mass radius
  rw [Finset.sum_comm, ← sub_div, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : 0 ≤ difference x y j
  · simp only [hj, ite_true, hq _, abs_of_nonneg hj]
    unfold difference
    ring
  · simp only [hj, ite_false, hp _, abs_of_neg (lt_of_not_ge hj)]
    unfold difference
    ring

theorem combine (p q : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j) (hq : ∀ i j, 0 ≤ q i j) :
    ∑ i, ∑ j, Real.sqrt (p i j*q i j) ≤
    ∑ j, Real.sqrt ((∑ i, p i j)*(∑ i, q i j)) := by
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => sum_sqrt_product _ _ (fun i => hp i j) (fun i => hq i j)

theorem info0 {x y : B → E} {a b : S × B → E} {e : ℝ}
    (hx : mass x + mass a = 1) (hy : mass y + mass b = 1)
    (ha : mass a = e) (hb : mass b = e)
    (cm : ∀ i j, marginal x a i j = marginal y b i j) :
    0 ≤ radius x y ∧ radius x y ≤ e ∧
      (∑ i, ‖a i‖ * ‖b i‖) ≤ Real.sqrt (e^2 - (radius x y)^2) := by
  let G : Game B S B (S × B) E := ⟨x,y,a,b,x,y,a,b⟩
  have ok : G.Valid e := ⟨hx,hy,ha.le,hb.le,cm,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  exact ok.info ha hb

variable [FiniteDimensional ℂ E]

theorem one_setting {x y : B → E} {a b : S × B → E} {e : ℝ} {u : I → ℝ}
    (hp : Balanced p) (hq : Balanced q)
    (rel : ∀ i, Related (p i) (q i) x y (u i))
    (hx : mass x + mass a = 1) (hy : mass y + mass b = 1)
    (ha : mass a = e) (hb : mass b = e)
    (cm : ∀ i j, marginal x a i j = marginal y b i j)
    {U V : J × O → E} (out : Readout (joinR x a) (joinR y b) U V)
    {P Q : J → ℝ} (PP : ∀ j, P j = ∑ k, ‖U (j,k)‖^2)
    (QQ : ∀ j, Q j = ∑ k, ‖V (j,k)‖^2) :
    Criterion e (radius x y) P Q := by
  classical
  have nx : mass U = 1 := out.xx.mass_eq.symm.trans (by rw [mass_join,hx])
  have ny : mass V = 1 := out.yy.mass_eq.symm.trans (by rw [mass_join,hy])
  have mx : ∑ j, P j = 1 := by simpa only [mass,Fintype.sum_prod_type,PP] using nx
  have my : ∑ j, Q j = 1 := by simpa only [mass,Fintype.sum_prod_type,QQ] using ny
  choose f g hf hg mf mg ov using fun i => (rel i).retain_one out
  have cs0 := common_sum hp hq x y
  refine ⟨fun j => by rw [PP]; positivity, fun j => by rw [QQ]; positivity, mx,my,
    (fun j => ∑ i, f i j), (fun j => ∑ i, g i j), ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [PP, ← hp.weights_sum]
    exact ⟨Finset.sum_nonneg fun i _ => (hf i j).1, Finset.sum_le_sum fun i _ => (hf i j).2⟩
  · intro j
    rw [QQ, ← hq.weights_sum]
    exact ⟨Finset.sum_nonneg fun i _ => (hg i j).1, Finset.sum_le_sum fun i _ => (hg i j).2⟩
  · rw [Finset.sum_comm]
    simp_rw [mf]
    rw [Finset.sum_add_distrib,hp.budget_sum,cs0]
    linarith
  · rw [Finset.sum_comm]
    simp_rw [mg]
    rw [Finset.sum_add_distrib,hq.budget_sum,cs0]
    linarith
  · have t := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ov i)).trans
      (combine f g (fun i j => (hf i j).1) (fun i j => (hg i j).1))
    rw [Finset.sum_sub_distrib,cs0] at t
    have pr := (price_sum hp hq a b).trans (info0 hx hy ha hb cm).2.2
    linarith

end Laws
open Laws Game

theorem Realize.necessary {Y : Type} [FiniteDimensional ℂ E]
    {P Q : Y → J → ℝ} {e : ℝ} (h : Realize B S E e P Q) (hl : e < 1) :
    ∃ r, 0 ≤ r ∧ r ≤ e ∧ ∀ y, Criterion e r (P y) (Q y) := by
  classical
  obtain ⟨T,inst,x,y,a,b,hx,hy,ha,hb,cm,hd,m⟩ := h.normalize hl
  obtain ⟨hr,hu,_⟩ := info0 hx hy ha hb cm
  have mx : mass x = 1-e := by linarith
  have my : mass y = 1-e := by linarith
  obtain ⟨W,wi,wj,hw⟩ := interpolate hd mx my (γ := 1) one_pos le_rfl (by intro i; simp)
  obtain ⟨n,p,q,s,hs,pi,qi,hp,hq⟩ := frame W hw
  have rel (i : Fin n) : Related (p i) (q i) x y (s i) := by
    refine ⟨hs i,?_,?_⟩
    · intro j hj
      rw [← wi j hj,pi]
    · intro j hj
      rw [← wj j hj,qi]
  refine ⟨_,hr,hu,?_⟩
  intro t
  obtain ⟨O,instO,U,V,ho,pp,qq⟩ := m t
  exact one_setting (p := p) (q := q) hp hq rel hx hy ha hb cm ho pp qq
end
end Light
end LightCombine

/-! ## 31. LightSimulateProof -/
section LightSimulateProof
/-! Constructive sufficiency for a family of finite-outcome laws. The input
tables depend only on the common e and r. Four output coordinates per
outcome separate two pure amplitudes from the two residual flags. -/

namespace Light
noncomputable section
namespace Sim

abbrev F := EuclideanSpace ℂ (Fin 2)
abbrev Op := F →ₗ[ℂ] F

def basis (i : Fin 2) : F := EuclideanSpace.single i 1
def amp (i : Fin 2) (x : ℝ) : F := (x : ℂ) • basis i

theorem norm_amp (i : Fin 2) (x : ℝ) : ‖amp i x‖^2 = x^2 := by
  simp [amp, basis, norm_smul]

theorem inner_amp (i j : Fin 2) (x y : ℝ) :
    inner ℂ (amp i x) (amp j y) = if i = j then ((x*y:ℝ):ℂ) else 0 := by
  unfold amp
  rw [inner_smul_left, inner_smul_right]
  by_cases hi : i = j <;> simp [basis, EuclideanSpace.inner_single_left, hi]

theorem corr_amp (i : Fin 2) (x y : ℝ) (L : Op) :
    inner ℂ (amp i x) (L (amp i y)) =
      ((x*y:ℝ):ℂ) * inner ℂ (basis i) (L (basis i)) := by
  unfold amp
  rw [map_smul, inner_smul_left, inner_smul_right]
  simp [mul_assoc]

def resp (L : Op) (p t : ℝ) : ℂ :=
  (p:ℂ)*inner ℂ (basis 0) (L (basis 0)) + (t:ℂ)*inner ℂ (basis 1) (L (basis 1))

def vac0 (t s : ℝ) : Fin 3 → F := ![0, amp 1 t, amp 0 s]
def vac1 (t s : ℝ) : Fin 3 → F := ![amp 1 t, 0, amp 0 s]
def exc (a b : ℝ) : Unit × Fin 3 → F := fun i => ![amp 0 a, amp 0 b, 0] i.2
def tile (x y u v : ℝ) : Fin 4 → F := ![amp 0 x, amp 0 y, amp 1 u, amp 1 v]

theorem tile_mass (x y u v : ℝ) : ∑ k, ‖tile x y u v k‖^2 = x^2+y^2+u^2+v^2 := by
  simp [tile, Fin.sum_univ_four, norm_amp, add_assoc]

theorem tile_corr (x y u v a b c d : ℝ) (L : Op) :
    corr (tile x y u v) (tile a b c d) L = resp L (x*a + y*b) (u*c + v*d) := by
  simp [tile, corr, Fin.sum_univ_four, corr_amp, resp]
  ring

theorem input_self (t s a b : ℝ) (L : Op) :
    corr (joinR (vac0 t s) (exc a b)) (joinR (vac0 t s) (exc a b)) L =
      resp L (s^2+a^2+b^2) (t^2) ∧
    corr (joinR (vac1 t s) (exc (-b) (-a))) (joinR (vac1 t s) (exc (-b) (-a))) L =
      resp L (s^2+a^2+b^2) (t^2) := by
  simp [corr,vac0,vac1,exc,joinR,Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_three, corr_amp, resp]
  constructor <;> ring

theorem input_cross (t s a b : ℝ) (L : Op) :
    corr (joinR (vac0 t s) (exc a b)) (joinR (vac1 t s) (exc (-b) (-a))) L =
      resp L (s^2-2*a*b) 0 ∧
    corr (joinR (vac1 t s) (exc (-b) (-a))) (joinR (vac0 t s) (exc a b)) L =
      resp L (s^2-2*a*b) 0 := by
  simp [corr,vac0,vac1,exc,joinR,Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_three, corr_amp, resp]
  constructor <;> ring

variable {J : Type} [Fintype J]

theorem corr_aggregate (U V : J × Fin 4 → F) (p q : J → ℝ) (L : Op)
    (h : ∀ j, corr (fun k => U (j,k)) (fun k => V (j,k)) L = resp L (p j) (q j)) :
    corr U V L = resp L (∑ j,p j) (∑ j,q j) := by
  unfold corr
  rw [Fintype.sum_prod_type]
  change (∑ j, corr (fun k => U (j,k)) (fun k => V (j,k)) L) = _
  simp_rw [h]
  simp only [resp,Finset.sum_add_distrib,Complex.ofReal_sum,Finset.sum_mul]


/-- Select the angle between the two residual pure amplitudes.
At zero available overlap we take cosine zero, including zero bins. -/
theorem choose_angle {f H : ℝ} (hf : 0 ≤ f) (hh : f ≤ H) :
    ∃ c d : ℝ, c^2+d^2 = 1 ∧ c*H = f := by
  by_cases hz : H = 0
  · exact ⟨0,1,by norm_num,by linarith⟩
  have hp : 0 < H := (hf.trans hh).lt_of_ne (Ne.symm hz)
  have hc : 0 ≤ f/H := div_nonneg hf hp.le
  have hu : f/H ≤ 1 := (div_le_one hp).mpr hh
  refine ⟨f/H,Real.sqrt (1-(f/H)^2),?_,div_mul_cancel₀ _ hz⟩
  rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-(f/H)^2)]
  ring

/-- Resolve the two pure components and the two flags independently in
each outcome bin. No division by a flag weight or by a bin probability. -/
theorem output {e r t s a b : ℝ} {P Q : J → ℝ} (h : Criterion e r P Q)
    (hf : 0 ≤ 1-e-r-Real.sqrt (e^2-r^2))
    (ht : t^2 = r) (hm : s^2+a^2+b^2 = 1-r)
    (hf' : s^2-2*a*b = 1-e-r-Real.sqrt (e^2-r^2)) :
    ∃ U V : J × Fin 4 → F,
      Readout (joinR (vac0 t s) (exc a b)) (joinR (vac1 t s) (exc (-b) (-a))) U V ∧
      (∀ j, P j = ∑ k, ‖U (j,k)‖^2) ∧ (∀ j, Q j = ∑ k, ‖V (j,k)‖^2) := by
  obtain ⟨_,_,hP,hQ,p,q,hp,hq,hp',hq',hover⟩ := h
  obtain ⟨c,d,hcd,hc⟩ := choose_angle hf hover
  let U : J × Fin 4 → F := fun jk =>
    tile (Real.sqrt (p jk.1)) 0 (Real.sqrt (P jk.1 - p jk.1)) 0 jk.2
  let V : J × Fin 4 → F := fun jk =>
    tile (c*Real.sqrt (q jk.1)) (d*Real.sqrt (q jk.1)) 0 (Real.sqrt (Q jk.1 - q jk.1)) jk.2
  have hv (j : J) : (c*Real.sqrt (q j))^2 + (d*Real.sqrt (q j))^2 = q j := by
    rw [mul_pow,mul_pow,← add_mul,hcd,Real.sq_sqrt (hq j).1,one_mul]
  have hxx (L : Op) : corr U U L = resp L (1-r) r := by
    rw [corr_aggregate U U p (fun j => P j - p j) L,Finset.sum_sub_distrib,hP,hp',
      show 1-(1-r) = r by ring]
    intro j
    dsimp only [U]
    rw [tile_corr]
    simp only [show (0:ℝ)^2 = 0 by norm_num,add_zero,← sq,Real.sq_sqrt (hp j).1,Real.sq_sqrt (sub_nonneg.mpr (hp j).2)]
  have hyy (L : Op) : corr V V L = resp L (1-r) r := by
    rw [corr_aggregate V V q (fun j => Q j - q j) L,Finset.sum_sub_distrib,hQ,hq',
      show 1-(1-r) = r by ring]
    intro j
    dsimp only [V]
    rw [tile_corr]
    simp only [show (0:ℝ)^2 = 0 by norm_num,zero_add,← sq,hv,Real.sq_sqrt (sub_nonneg.mpr (hq j).2)]
  have hxy (L : Op) : corr U V L = resp L (s^2-2*a*b) 0 := by
    rw [corr_aggregate U V (fun j => c*Real.sqrt (p j*q j)) (fun _ => 0) L,
      ← Finset.mul_sum,hc,Finset.sum_const_zero,hf']
    intro j
    dsimp only [U,V]
    rw [tile_corr, Real.sqrt_mul (hp j).1]
    congr 1 <;> ring
  have hyx (L : Op) : corr V U L = resp L (s^2-2*a*b) 0 := by
    rw [corr_aggregate V U (fun j => c*Real.sqrt (p j*q j)) (fun _ => 0) L,
      ← Finset.mul_sum,hc,Finset.sum_const_zero,hf']
    intro j
    dsimp only [U,V]
    rw [tile_corr, Real.sqrt_mul (hp j).1]
    congr 1 <;> ring
  refine ⟨U,V,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro L
    rw [(input_self t s a b L).1,hm,ht,hxx]
  · intro L
    rw [(input_self t s a b L).2,hm,ht,hyy]
  · intro L
    rw [(input_cross t s a b L).1,hxy]
  · intro L
    rw [(input_cross t s a b L).2,hyx]
  · intro j
    dsimp only [U]
    rw [tile_mass,Real.sq_sqrt (hp j).1,Real.sq_sqrt (sub_nonneg.mpr (hp j).2)]
    ring
  · intro j
    dsimp only [V]
    rw [tile_mass,hv,Real.sq_sqrt (sub_nonneg.mpr (hq j).2)]
    ring

end Sim
end
end Light
end LightSimulateProof

/-! ## 32. LightSimulate -/
section LightSimulate
/-! The same two prepared states realise every setting that passes
the retained-overlap criterion for a single common radius. -/

namespace Light
noncomputable section
open Sim

theorem simulate {Y J : Type} [Fintype J] (P Q : Y → J → ℝ) {e r : ℝ}
    (he : 0 ≤ e) (hl : e ≤ threeLimit) (hr : 0 ≤ r) (hre : r ≤ e)
    (h : ∀ y, Criterion e r (P y) (Q y)) :
    Realize (Fin 3) Unit (EuclideanSpace ℂ (Fin 2)) e P Q := by
  let a := Real.sqrt ((e+r)/2)
  let b := Real.sqrt ((e-r)/2)
  let t := Real.sqrt r
  let s := Real.sqrt (1-e-r)
  have ht : t^2 = r := Real.sq_sqrt hr
  have hs : s^2 = 1-e-r := Real.sq_sqrt (by linarith [threeLimit_bounds.2])
  have ha : a^2 = (e+r)/2 := Real.sq_sqrt (by linarith)
  have hb : b^2 = (e-r)/2 := Real.sq_sqrt (by linarith)
  have hk : 2*a*b = Real.sqrt (e^2-r^2) := by
    have eq : (2*a*b)^2 = e^2-r^2 := by
      rw [mul_pow, mul_pow, ha, hb]
      ring
    rw [← eq, Real.sqrt_sq (by unfold a b; positivity)]
  refine ⟨vac0 t s,vac1 t s,exc a b,exc (-b) (-a),?_,?_,?_,?_,?_,?_⟩
  · simp [mass,vac0,exc,Fintype.sum_prod_type,Fin.sum_univ_three,norm_amp]
    linarith
  · simp [mass,vac1,exc,Fintype.sum_prod_type,Fin.sum_univ_three,norm_amp]
    linarith
  · simp [mass,exc,Fintype.sum_prod_type,Fin.sum_univ_three,norm_amp]
    linarith
  · simp [mass,exc,Fintype.sum_prod_type,Fin.sum_univ_three,norm_amp]
    linarith
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Game.marginal,vac0,vac1,exc,inner_amp,Complex.ext_iff,-inner_self_eq_norm_sq_to_K] <;> linarith
  · intro y
    have hm : s^2+a^2+b^2 = 1-r := by linarith
    have hf : s^2-2*a*b = 1-e-r-Real.sqrt (e^2-r^2) := by rw [hs,hk]
    obtain ⟨U,V,hread,hP,hQ⟩ := output (h y) (three_overlap he hl hr hre) ht hm hf
    exact ⟨Fin 4,inferInstance,U,V,hread,hP,hQ⟩

/-- At and above the perfect threshold, every normalized family can be
realized. A single pair at the threshold suffices for the entire family. -/
theorem simulate_perfect {Y J : Type} [Fintype J] (P Q : Y → J → ℝ) {e : ℝ}
    (he : threeLimit ≤ e)
    (h : ∀ y, (∀ j, 0 ≤ P y j) ∧ (∀ j, 0 ≤ Q y j) ∧
      (∑ j, P y j) = 1 ∧ (∑ j, Q y j) = 1) :
    Realize (Fin 3) Unit (EuclideanSpace ℂ (Fin 2)) e P Q := by
  let r := (1-threeLimit)/2
  have hr : 0 ≤ r := by unfold r; linarith [threeLimit_bounds.2]
  have hr' : r ≤ threeLimit := by
    unfold r threeLimit
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hsq : threeLimit^2-r^2 = r^2 := by
    unfold r threeLimit
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hsub {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (1-r)*x ∧ (1-r)*x ≤ x := by
    have hr1 : 0 ≤ 1-r := by linarith [threeLimit_bounds.2]
    exact ⟨mul_nonneg hr1 hx,by nlinarith [mul_nonneg hr hx]⟩
  have pass (y : Y) : Criterion threeLimit r (P y) (Q y) := by
    obtain ⟨hp,hq,hp',hq'⟩ := h y
    refine ⟨hp,hq,hp',hq',fun j => (1-r)*P y j,fun j => (1-r)*Q y j,
      fun j => hsub (hp j),fun j => hsub (hq j),?_,?_,?_⟩
    · rw [← Finset.mul_sum,hp',mul_one]
    · rw [← Finset.mul_sum,hq',mul_one]
    · rw [hsq, Real.sqrt_sq hr, show 1-threeLimit-r-r=0 by unfold r;ring]
      exact Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  obtain ⟨x,y,a,b,hx,hy,ha,hb,hm,ho⟩ :=
    simulate P Q threeLimit_bounds.1.le le_rfl hr hr' pass
  exact ⟨x,y,a,b,hx,hy,ha.trans he,hb.trans he,hm,ho⟩

end
end Light
end LightSimulate

/-! ## 33. LightSender -/
section LightSender
/-!
# One prior state and two sender isometries

Write a pure prior in receiver basis B by its rows p : B → K. The sender
acts on K, the receiver's index is left untouched. The sender's image is a
direct sum of one environment copy per signal level. Discarding E yields
the two factor families in the game. No inversion of the marginal is used.
-/

noncomputable section
namespace Light
open LinearMap

/-- Equal finite Gram lists admit a common realisation by isometries.
The source space is a finite-dimensional submodule of the first codomain.
The result holds for dependent rows and for zero rows. -/
theorem sameGram_source {I H J : Type*} [Fintype I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (x : I → H) (y : I → J) (h : ∀ i j, inner ℂ (x i) (x j) = inner ℂ (y i) (y j)) :
    ∃ (K : Submodule ℂ H) (p : I → K) (U : K →ₗᵢ[ℂ] H) (V : K →ₗᵢ[ℂ] J),
      FiniteDimensional ℂ K ∧ Module.finrank ℂ K ≤ Fintype.card I ∧
      (∀ i, U (p i) = x i) ∧ (∀ i, V (p i) = y i) := by
  classical
  let A := Fintype.linearCombination ℂ x
  let C := Fintype.linearCombination ℂ y
  have heq (u : I → ℂ) : ‖C u‖ = ‖A u‖ := by
    have hi : inner ℂ (C u) (C u) = inner ℂ (A u) (A u) := by
      simp only [C, A, Fintype.linearCombination_apply, sum_inner, inner_smul_left,
        inner_sum, inner_smul_right, h]
    have hn : ‖C u‖^2 = ‖A u‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hi]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn
  have hsurj : A.rangeRestrict.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨v, u, rfl⟩
    exact ⟨u, rfl⟩
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict hsurj
  have hR' (v : A.range) : A (R v) = v.val :=
    congrArg Subtype.val (LinearMap.congr_fun hR v)
  let V : A.range →ₗᵢ[ℂ] J := ⟨C ∘ₗ R, fun v => by
    rw [LinearMap.comp_apply, heq, hR']
    rfl⟩
  have hV (u : I → ℂ) : V (A.rangeRestrict u) = C u := by
    have hA : A (R (A.rangeRestrict u) - u) = 0 := by
      rw [map_sub, hR']
      exact sub_self _
    have hC := heq (R (A.rangeRestrict u) - u)
    rw [hA, norm_zero, norm_eq_zero, map_sub, sub_eq_zero] at hC
    exact hC
  let p := fun i => A.rangeRestrict (Pi.single i (1 : ℂ))
  refine ⟨A.range, p, A.range.subtypeₗᵢ, V, inferInstance, ?_, ?_, ?_⟩
  · simpa only [Module.finrank_pi] using A.finrank_range_le
  · intro i
    change A (Pi.single i 1) = x i
    simp [A, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  · intro i
    unfold p
    rw [hV]
    simp [C, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]

namespace Game
variable {S B O P E : Type} [Fintype S] [Fintype B] [Fintype O] [Fintype P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Sender output is a signal level carrying an environment vector.
The first summand contains just the vacuum level. -/
abbrev SignalEnv (S E : Type) := PiLp 2 (fun _ : Unit ⊕ S => E)

def signalRows (x : B → E) (a : S × B → E) (i : B) : SignalEnv S E :=
  WithLp.toLp 2 (Sum.elim (fun _ => x i) (fun s => a (s,i)))

omit [Fintype B] in
theorem signalRows_inner (x : B → E) (a : S × B → E) (i j : B) :
    inner ℂ (signalRows x a i) (signalRows x a j) = marginal x a i j := by
  simp [signalRows, PiLp.inner_apply, Fintype.sum_sum_type, marginal]

omit [InnerProductSpace ℂ E] in
theorem signalRows_mass (x : B → E) (a : S × B → E) :
    mass (signalRows x a) = mass x + mass a := by
  simp only [mass, PiLp.norm_sq_eq_of_L2, signalRows,
    Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_add_distrib, Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun i s => ‖a (s,i)‖ ^ 2)]

/-- Arbitrary sender isometries on a common normalised prior give the same
receiver marginal. This direction does not need a dimension restriction. -/
theorem sender_common {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : B → E) (a b : S × B → E) (p : B → H)
    (U V : H →ₗᵢ[ℂ] SignalEnv S E)
    (hp : mass p = 1)
    (hx : ∀ i, U (p i) = signalRows x a i) (hy : ∀ i, V (p i) = signalRows y b i) :
    mass x + mass a = 1 ∧ mass y + mass b = 1 ∧
      ∀ i j, marginal x a i j = marginal y b i j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← signalRows_mass, ← hp]
    exact Finset.sum_congr rfl fun i _ => by rw [← hx, U.norm_map]
  · rw [← signalRows_mass, ← hp]
    exact Finset.sum_congr rfl fun i _ => by rw [← hy, V.norm_map]
  · intro i j
    rw [← signalRows_inner, ← signalRows_inner, ← hx, ← hx, ← hy, ← hy,
        U.inner_map_map, V.inner_map_map]

/-- Exact characterisation of the normalisation and common-marginal
conditions. The existence statement explicitly asserts finite dimension
as well as its numerical bound. -/
theorem sender_iff (x y : B → E) (a b : S × B → E) :
    (mass x + mass a = 1 ∧ mass y + mass b = 1 ∧
      ∀ i j, marginal x a i j = marginal y b i j) ↔
    ∃ (K : Submodule ℂ (SignalEnv S E)) (p : B → K) (U V : K →ₗᵢ[ℂ] SignalEnv S E),
      FiniteDimensional ℂ K ∧ Module.finrank ℂ K ≤ Fintype.card B ∧ mass p = 1 ∧
      (∀ i, U (p i) = signalRows x a i) ∧ (∀ i, V (p i) = signalRows y b i) := by
  constructor
  · rintro ⟨hn, _, hc⟩
    obtain ⟨K,p,U,V,hfin,hcard,hx,hy⟩ := sameGram_source (signalRows x a) (signalRows y b)
      (fun i j => by rw [signalRows_inner, signalRows_inner, hc])
    refine ⟨K,p,U,V,hfin,hcard,?_,hx,hy⟩
    rw [← hn, ← signalRows_mass]
    exact Finset.sum_congr rfl fun i _ => by rw [← hx, U.norm_map]
  · rintro ⟨K,p,U,V,_,_,hp,hx,hy⟩
    exact sender_common x y a b p U V hp hx hy

/-- Within a valid game the sender needs no prior dimension larger than
the receiver's. Neither the signal level nor the environment adds prior
memory in this realisation. -/
theorem Valid.sender {g : Game B S O P E} {e : ℝ} (h : g.Valid e) :
    ∃ (K : Submodule ℂ (SignalEnv S E)) (p : B → K) (U V : K →ₗᵢ[ℂ] SignalEnv S E),
      FiniteDimensional ℂ K ∧ Module.finrank ℂ K ≤ Fintype.card B ∧ mass p = 1 ∧
      (∀ i, U (p i) = signalRows g.x g.a i) ∧ (∀ i, V (p i) = signalRows g.y g.b i) :=
  (sender_iff g.x g.y g.a g.b).mp ⟨h.nx,h.ny,h.common⟩

end Game
end Light
end
end LightSender

/-! ## 34. LightOutcomes -/
section LightOutcomes
/-! Exact operational criterion. One parameter r must work for every test. -/
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Y : Type} {P Q : Y → J → ℝ} {e : ℝ}

def Possible (e : ℝ) (P Q : Y → J → ℝ) : Prop :=
  ∃ (B S E : Type) (_b : Fintype B) (_s : Fintype S)
    (_n : NormedAddCommGroup E) (_i : InnerProductSpace ℂ E)
    (_f : FiniteDimensional ℂ E), Realize B S E e P Q

theorem small_possible (h : Realize (Fin 3) Unit (EuclideanSpace ℂ (Fin 2)) e P Q) :
    Possible e P Q :=
  ⟨Fin 3, Unit, EuclideanSpace ℂ (Fin 2), inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,h⟩

theorem probability_criterion (he : 0 ≤ e) (hl : e ≤ threeLimit) :
    Possible e P Q ↔ ∃ r, 0 ≤ r ∧ r ≤ e ∧ ∀ t, Criterion e r (P t) (Q t) := by
  constructor
  · rintro ⟨B,S,E,_,_,_,_,_,h⟩
    exact h.necessary (by linarith [threeLimit_bounds.2])
  · rintro ⟨r,hr,hu,h⟩
    exact small_possible (simulate P Q he hl hr hu h)

theorem Possible.laws (h : Possible e P Q) (t : Y) :
    (∀ j, 0 ≤ P t j) ∧ (∀ j, 0 ≤ Q t j) ∧
    (∑ j, P t j) = 1 ∧ (∑ j, Q t j) = 1 := by
  obtain ⟨B,S,E,_,_,_,_,_,x,y,a,b,hx,hy,_,_,_,m⟩ := h
  obtain ⟨O,_,U,V,hout,pp,qq⟩ := m t
  have nx : mass U = 1 := hout.xx.mass_eq.symm.trans (by rw [mass_join,hx])
  have ny : mass V = 1 := hout.yy.mass_eq.symm.trans (by rw [mass_join,hy])
  exact ⟨fun j => by rw [pp]; positivity,fun j => by rw [qq]; positivity,
    by simpa only [mass,Fintype.sum_prod_type,pp] using nx,
    by simpa only [mass,Fintype.sum_prod_type,qq] using ny⟩

theorem probability_above (hl : threeLimit ≤ e) :
    Possible e P Q ↔ ∀ t, (∀ j, 0 ≤ P t j) ∧ (∀ j, 0 ≤ Q t j) ∧
    (∑ j, P t j) = 1 ∧ (∑ j, Q t j) = 1 :=
  ⟨Possible.laws,fun h => small_possible (simulate_perfect P Q hl h)⟩

theorem all_outcomes (he : 0 ≤ e) :
    Possible e P Q ↔ Realize (Fin 3) Unit (EuclideanSpace ℂ (Fin 2)) e P Q := by
  refine ⟨fun h => ?_,small_possible⟩
  rcases le_total e threeLimit with hl|hl
  · obtain ⟨r,hr,hu,pass⟩ := (probability_criterion he hl).mp h
    exact simulate P Q he hl hr hu pass
  · exact simulate_perfect P Q hl h.laws

end
end Light
end LightOutcomes

/-! ## 35. LightSupport -/
section LightSupport
/-! The dimension bound counts the rank of the receiver marginal, not the
size of an ambient array. Unoccupied coordinates can be removed exactly. -/
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Game
open Matrix

def trim (p : B → Prop) (x : B → E) (i : Subtype p) := x i
def trimS (p : B → Prop) (x : S × B → E) (i : S × Subtype p) := x (i.1,i.2)
theorem trim_corr (p : B → Prop) [DecidablePred p] (x y : B → E)
    (hx : ∀ i, ¬ p i → x i = 0) : Same (trim p x) (trim p y) x y := by
  intro L
  unfold corr trim
  rw [← Finset.sum_subtype (Finset.univ.filter p) (by simp :
    ∀ i, i ∈ Finset.univ.filter p ↔ p i) (fun i => inner ℂ (x i) (L (y i)))]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi ho => ?_
  rw [hx i (fun h => ho (Finset.mem_filter.mpr ⟨hi,h⟩)), inner_zero_left]

theorem trimS_corr (p : B → Prop) [DecidablePred p] (x y : S × B → E)
    (hx : ∀ i, ¬ p i → ∀ s, x (s,i) = 0) : Same (trimS p x) (trimS p y) x y := by
  intro L
  unfold corr
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun s _ =>
    trim_corr p (fun i => x (s,i)) (fun i => y (s,i)) (fun i h => hx i h s) L

omit [Fintype B] in
theorem row_zero (x : B → E) (a : S × B → E) (i : B)
    (h : marginal x a i i = 0) : x i = 0 ∧ ∀ s, a (s,i) = 0 := by
  rw [← signalRows_inner,inner_self_eq_zero] at h
  have v := congrArg (WithLp.ofLp) h
  exact ⟨congrFun v (Sum.inl ()), fun s => congrFun v (Sum.inr s)⟩

variable {e : ℝ}

theorem Valid.compress {g : Game B S O P E} (h : g.Valid e) :
    ∃ (K : Type) (_f : Fintype K) (f : Game K S O P E),
      f.Valid e ∧ f.distance = g.distance ∧ Fintype.card K = (marginalMat g.x g.a).rank := by
  classical
  have hm : (marginalMat g.x g.a).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    rw [marginalMat_apply,marginalMat_apply,← signalRows_inner,← signalRows_inner]
    exact inner_conj_symm _ _
  let Q := hm.eigenvectorUnitary
  let d := Game.mk (changeBasis Q g.x) (changeBasis Q g.y) (changeExcited Q g.a)
    (changeExcited Q g.b) g.u g.v g.w g.z
  have hd : d.Valid e := (rebase h Q).1
  let p (i : B) := hm.eigenvalues i ≠ 0
  have hh (i : B) (hi : ¬ p i) : marginal d.x d.a i i = 0 := by
    have ui := hm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at ui
    rw [← marginalMat_apply]
    dsimp only [d,Q]
    rw [marginalMat_change,ui, diagonal_apply]
    simp [not_ne_iff.mp hi]
  have hx (i : B) (hi : ¬ p i) := row_zero d.x d.a i (hh i hi)
  have hy (i : B) (hi : ¬ p i) := row_zero d.y d.b i ((hd.common i i).symm.trans (hh i hi))
  let f := Game.mk (trim p d.x) (trim p d.y) (trimS p d.a) (trimS p d.b) d.u d.v d.w d.z
  have ex : mass f.x = mass d.x := (trim_corr p d.x d.x (fun i hi => (hx i hi).1)).mass_eq
  have ey : mass f.y = mass d.y := (trim_corr p d.y d.y (fun i hi => (hy i hi).1)).mass_eq
  have ea : mass f.a = mass d.a := (trimS_corr p d.a d.a (fun i hi => (hx i hi).2)).mass_eq
  have eb : mass f.b = mass d.b := (trimS_corr p d.b d.b (fun i hi => (hy i hi).2)).mass_eq

  refine ⟨Subtype p, inferInstance, f, ?_, rfl, hm.rank_eq_card_non_zero_eigs.symm⟩
  refine ⟨by rw [ex,ea,hd.nx],by rw [ey,eb,hd.ny],ea.le.trans hd.ax,eb.le.trans hd.ay,
    fun i j => hd.common i j,?_⟩
  have aux (x y : B → E) (a b : S × B → E)
      (hz : ∀ i, ¬ p i → x i = 0 ∧ ∀ s, a (s,i) = 0) (L : E →ₗ[ℂ] E) :
      corr (joinR (trim p x) (trimS p a)) (joinR (trim p y) (trimS p b)) L =
        corr (joinR x a) (joinR y b) L := by
    rw [corr_join, corr_join, trim_corr p x y (fun i hi => (hz i hi).1) L,
      trimS_corr p a b (fun i hi => (hz i hi).2) L]
  exact ⟨fun L => (aux d.x d.x d.a d.a hx L).trans (hd.out.xx L),
    fun L => (aux d.y d.y d.b d.b hy L).trans (hd.out.yy L),
    fun L => (aux d.x d.y d.a d.b hx L).trans (hd.out.xy L),
    fun L => (aux d.y d.x d.b d.a hy L).trans (hd.out.yx L)⟩

theorem Valid.rank_two_upper [FiniteDimensional ℂ E] {g : Game B S O P E}
    (h : g.Valid e) (rank : (marginalMat g.x g.a).rank ≤ 2) (he : 0 ≤ e) (hl : e ≤ twoLimit) :
    ∃ r, 0 ≤ r ∧ r ≤ e ∧ g.distance ≤ twoAt e r := by
  obtain ⟨K,_,f,hf,sc,card⟩ := h.compress
  rw [← sc]
  exact hf.two_upper (card.le.trans rank) he hl
end Game
end
end Light
end LightSupport

/-! ## 36. LightAlone -/
section LightAlone
/-! The unassisted reference value is also sharp in the same game. -/
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def aloneAt (e : ℝ) := 2 * Real.sqrt (e*(1-e))

theorem achieve1 {e : ℝ} (he : 0 ≤ e) (hu : e ≤ 1/2) :
    Achievable 1 e (aloneAt e) := by
  let a := Real.sqrt (1-e)
  let b := Real.sqrt e
  have ha : a^2 = 1-e := Real.sq_sqrt (by linarith)
  have hb : b^2 = e := Real.sq_sqrt he
  obtain ⟨x,y,z,w,hx,hy,hxy,t⟩ := pure_meter (m:=1) (n:=1) (h:=1-2*e)
    one_pos.le one_pos.le le_rfl (by nlinarith)
  have score : x^2-y^2 = aloneAt e := by
    rw [t, show ((1+1:ℝ)/2)^2-(1-2*e)^2 = 2^2*(e*(1-e)) by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    unfold aloneAt
    ring
  let X : Amp 1 := ![![a,0]]
  let X' : Amp 1 := ![![b,0]]
  let Y' : Amp 1 := ![![-b,0]]
  let U : Amp 2 := ![![x,0], ![0,0]]
  let V : Amp 2 := ![![y,0], ![0,0]]
  let U' : Amp 2 := ![![z,0], ![0,0]]
  let V' : Amp 2 := ![![w,0], ![0,0]]
  refine ⟨X,X,X',Y',U,V,U',V',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    try
      intro i j
      fin_cases i <;> fin_cases j
  all_goals
    simp [massA, rowG, colG, Fin.sum_univ_two,
      X,X',Y',U,V,U',V',Complex.ext_iff,Complex.normSq_apply]
  all_goals linarith

theorem Game.Valid.unassisted [FiniteDimensional ℂ E] {g : Game B S O P E}
    {e : ℝ} (h : g.Valid e) (dim : Fintype.card B ≤ 1) (he : 0 ≤ e) (hu : e ≤ 1/2) :
    g.distance ≤ aloneAt e := by
  classical
  obtain ⟨d,hd,ed,a,b⟩ := h.pad (by linarith)
  obtain ⟨f,hf,sc,fa,fb,diag⟩ := hd.rotate
  have ma := fa.trans a
  have mb := fb.trans b
  have sz : ∑ i, difference f.x f.y i = 0 := by
    simp only [difference,Finset.sum_sub_distrib]
    change mass f.x - mass f.y = 0
    linarith [hf.nx,hf.ny]
  have eq (i : B) : difference f.x f.y i = 0 := by
    have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp dim
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ ne => (ne (Subsingleton.elim j i)).elim)] at sz
    exact sz
  have r : radius f.x f.y = 0 := by simp [radius,eq]
  have w : f.distance ≤ Real.sqrt (1^2-(1-2*e)^2) := by
    refine rational_ceiling one_pos (by linarith) (by linarith) ?_
    intro q hq hq1
    have t := hf.rational ma mb diag (γ := 1) one_pos le_rfl (by intro i; simp) q hq hq1
    rw [r,div_one,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,sub_zero,Real.sqrt_sq he] at t
    linarith
  rw [show (1:ℝ)^2-(1-2*e)^2 = 2^2*(e*(1-e)) by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),
    sc,ed] at w
  exact w

theorem one_level (e : ℝ) (he : 0 ≤ e) :
    ∃ a : Small 1, a.Valid e ∧ a.distance = aloneAt (min e (1/2)) ∧
    ∀ {B S O P E : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (g : Game B S O P E), g.Valid e → (Game.marginalMat g.x g.a).rank ≤ 1 →
        g.success ≤ a.success := by
  obtain ⟨a,ha,sc⟩ := (achieve1 (le_min he (by norm_num : (0:ℝ) ≤ 1/2)) (min_le_right _ _)).game
  have ok := ha.weaken (min_le_left _ _)
  refine ⟨a,ok,sc,?_⟩
  intro B S O P E _ _ _ _ _ _ _ g hg dim
  rw [hg.success_eq,ok.success_eq,sc]
  obtain ⟨K,_,f,hf,eq,card⟩ := hg.compress
  rcases le_total e (1/2) with h|h
  · rw [min_eq_left h,← eq]
    linarith [hf.unassisted (card.le.trans dim) he h]
  · rw [min_eq_right h]
    have one : aloneAt (1/2) = 1 := by
      unfold aloneAt
      rw [show (1:ℝ)/2*(1-1/2) = (1/2)^2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    linarith [hg.trivial_bound]

end
end Light
end LightAlone

/-! ## 37. LightEnergy -/
section LightEnergy
/-! Energy in the eigenbasis of the transmitted signal. The vacuum is
the distinguished zero-cost mode. Each other mode costs at least one.
Only the two amplitudes at costs zero and one are needed to attain the bound. -/
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open Game Filter Topology
variable {e : ℝ}

def energy (w : S → ℝ) (a : S × B → E) := ∑ i, w i.1 * ‖a i‖^2

omit [InnerProductSpace ℂ E] in
theorem nonvacuum_le_energy (w : S → ℝ) (hw : ∀ i, 1 ≤ w i) (a : S × B → E) :
    mass a ≤ energy w a :=
  Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (sq_nonneg _) (hw i.1)

omit [InnerProductSpace ℂ E] in
theorem unit_energy (a : S × B → E) : energy (fun _ => 1) a = mass a := by
  simp [energy,mass]

def EnergyGame (g : Game B S O P E) (e : ℝ) (w : S → ℝ) : Prop :=
  (∀ i, 1 ≤ w i) ∧ mass g.x + mass g.a = 1 ∧ mass g.y + mass g.b = 1 ∧
  energy w g.a ≤ e ∧ energy w g.b ≤ e ∧
  (∀ i j, marginal g.x g.a i j = marginal g.y g.b i j) ∧
  Readout g.left g.right g.posOut g.negOut

theorem EnergyGame.valid {g : Game B S O P E} {w : S → ℝ} (h : EnergyGame g e w) : g.Valid e :=
  ⟨h.2.1,h.2.2.1,(nonvacuum_le_energy w h.1 _).trans h.2.2.2.1,
   (nonvacuum_le_energy w h.1 _).trans h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩

theorem Game.Valid.unit {g : Game B S O P E} (h : g.Valid e) : EnergyGame g e (fun _ => 1) :=
  ⟨fun _ => le_rfl,h.nx,h.ny,by rw [unit_energy]; exact h.ax,by rw [unit_energy]; exact h.ay,
   h.common,h.out⟩

theorem energy_three (he : 0 ≤ e) :
    ∃ a : Small 3, EnergyGame a e (fun _ => 1) ∧
    ∀ {B S O P E : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (g : Game B S O P E) (w : S → ℝ), EnergyGame g e w →
      g.success ≤ a.success := by
  obtain ⟨a,ha,maximal⟩ := three_level_conjecture he
  refine ⟨a,ha.unit,?_⟩
  intro B S O P E _ _ _ _ _ _ _ g w h
  exact maximal g h.valid


theorem energy_two (he : 0 ≤ e) :
    ∃ a : Small 2, EnergyGame a e (fun _ => 1) ∧
    ∀ {B S O P E : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (g : Game B S O P E) (w : S → ℝ), EnergyGame g e w →
      (marginalMat g.x g.a).rank ≤ 2 → g.success ≤ a.success := by
  obtain ⟨a,ha,maximal⟩ := two_level_bound he
  refine ⟨a,ha.unit,?_⟩
  intro B S O P E _ _ _ _ _ _ _ g w h dim
  obtain ⟨K,_,f,hf,sc,card⟩ := h.valid.compress
  have hh := maximal f hf (card.le.trans dim)
  rw [hf.success_eq,sc,← h.valid.success_eq] at hh
  exact hh

theorem two_limit {A : Type*} {F : Filter A} [F.NeBot]
    {z : A → ℝ} {v d : ℝ} (opt : Optimal2 e d)
    (h : ∀ᶠ i in F, ∃ (B S O P E : Type) (_ : Fintype B) (_ : Fintype S)
      (_ : Fintype O) (_ : Fintype P) (_ : NormedAddCommGroup E)
      (_ : InnerProductSpace ℂ E) (_ : FiniteDimensional ℂ E) (g : Game B S O P E),
      g.Valid e ∧ (marginalMat g.x g.a).rank ≤ 2 ∧ z i = g.success)
    (ht : Tendsto z F (𝓝 v)) : v ≤ (1+d)/2 := by
  apply le_of_tendsto ht
  filter_upwards [h] with i hi
  obtain ⟨B,S,O,P,E,_,_,_,_,_,_,_,g,hg,dim,eq⟩ := hi
  obtain ⟨K,_,f,hf,sc,card⟩ := hg.compress
  rw [eq,hg.success_eq,← sc]
  linarith [opt.2 f hf (card.le.trans dim)]
end
end Light
end LightEnergy

/-! ## 38. LightDensity -/
section LightDensity
/-! Conventional density matrices and a binary effect in the signal-energy basis.
We store conjugate amplitudes, so the ordinary state is the Gram matrix. -/
namespace Light
noncomputable section
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Density
open Game Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable [DecidableEq I]
theorem factor (M : Matrix I I ℂ) (h : M.PosSemidef) :
    ∃ Q : Matrix I I ℂ, star Q * Q = M ∧ Q * star Q = M := by
  have hs : (CFC.sqrt M).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  refine ⟨CFC.sqrt M,?_⟩
  rw [show star (CFC.sqrt M) = CFC.sqrt M from hs.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ h.nonneg]
  exact ⟨rfl,rfl⟩

def rho (x : I → E) : Matrix I I ℂ := Lgram x x LinearMap.id
theorem gram_factor (M : Matrix I I ℂ) (h : M.PosSemidef) :
    ∃ x : I → EuclideanSpace ℂ I, rho x = M := by
  obtain ⟨Q,hq,_⟩ := factor M h
  refine ⟨fun i => WithLp.toLp 2 (fun j => Q j i),?_⟩
  ext i j
  rw [← hq]
  simp only [rho,Lgram,of_apply,LinearMap.id_apply,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Matrix.mul_apply,Matrix.star_eq_conjTranspose,conjTranspose_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [DecidableEq I] in
theorem tr (x : I → E) : (rho x).trace.re = mass x := (mass_re x).symm

omit [DecidableEq I] in
theorem measured (x y : I → E) (L : E →ₗ[ℂ] E) (M : Matrix I I ℂ) :
    corr (changeBasis M x) (changeBasis M y) L =
    Matrix.trace (Lgram x y L * (M * star M)) := by
  change trace (Lgram _ _ _) = _
  rw [Lgram_change,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem born (x : I → E) (M : Matrix I I ℂ) :
    mass (changeBasis M x) = (rho x * (M * star M)).trace.re := by
  rw [mass_re,measured]
  rfl

theorem measure {M N : Matrix I I ℂ} (h : M * star M + N * star N = 1) (x y : I → E) :
    Same x y (joinR (changeBasis M x) (changeBasis N x))
      (joinR (changeBasis M y) (changeBasis N y)) := by
  intro L
  rw [corr_join,measured,measured,← Matrix.trace_add,← mul_add,h,mul_one]
  rfl

abbrev Space (B S : Type) := B ⊕ (S × B)
abbrev State (B S : Type) := Matrix (Space B S) (Space B S) ℂ

def marg (M : State B S) : Matrix B B ℂ := Matrix.of fun i j =>
  M (.inl i) (.inl j) + ∑ s, M (.inr (s,i)) (.inr (s,j))

def cost (M : State B S) (w : S → ℝ) := ∑ i : S × B, w i.1 * (M (.inr i) (.inr i)).re
def joint (x : B → E) (a : S × B → E) := rho (joinR x a)

omit [Fintype B] in
theorem marg_joint (x : B → E) (a : S × B → E) :
    marg (joint x a) = marginalMat x a := by
  ext i j
  rw [marginalMat_apply]
  rfl

theorem cost_joint (x : B → E) (a : S × B → E) (w : S → ℝ) :
    cost (joint x a) w = energy w a := by
  exact Finset.sum_congr rfl fun i _ => congrArg (w i.1 * ·) (inner_sq_re (a i))

theorem prepare (M : State B S) (h : M.PosSemidef) :
    ∃ (x : B → EuclideanSpace ℂ (Space B S)) (a : S × B → EuclideanSpace ℂ (Space B S)),
      joint x a = M := by
  classical
  obtain ⟨f,hf⟩ := gram_factor M h
  have z : joinR (fun i => f (Sum.inl i)) (fun i => f (Sum.inr i)) = f := by
    funext i
    cases i <;> rfl
  exact ⟨_,_,(congrArg rho z).trans hf⟩

variable [DecidableEq B] [DecidableEq S]
structure Admissible (M N T : State B S) (e : ℝ) (w : S → ℝ) : Prop where
  first : M.PosSemidef
  second : N.PosSemidef
  first_tr : M.trace = 1
  second_tr : N.trace = 1
  effect : T.PosSemidef
  complement : (1 - T).PosSemidef
  prior : marg M = marg N
  gap : ∀ s, 1 ≤ w s
  capM : cost M w ≤ e
  capN : cost N w ≤ e

def probability (M N T : State B S) :=
  ((M*T).trace.re + (N*(1-T)).trace.re) / 2

variable {M N T : State B S} {e : ℝ} {w : S → ℝ}
theorem Admissible.game (h : Admissible M N T e w) :
    ∃ g : Game B S (Space B S) (Space B S) (EuclideanSpace ℂ (Space B S)),
      EnergyGame g e w ∧ g.success = probability M N T ∧ marginalMat g.x g.a = marg M := by
  obtain ⟨x,a,rfl⟩ := prepare M h.first
  obtain ⟨y,b,rfl⟩ := prepare N h.second
  obtain ⟨A,_,ha⟩ := factor T h.effect
  obtain ⟨D,_,hd⟩ := factor (1-T) h.complement
  have eq : A * star A + D * star D = 1 := by rw [ha,hd,add_sub_cancel]
  let g := Game.mk x y a b (changeBasis A (joinR x a)) (changeBasis A (joinR y b))
    (changeBasis D (joinR x a)) (changeBasis D (joinR y b))
  refine ⟨g,⟨h.gap,?_,?_,?_,?_,?_,?_⟩,?_,(marg_joint x a).symm⟩
  · change mass x + mass a = 1
    rw [← mass_join,← tr]
    change (joint x a).trace.re = _
    rw [h.first_tr,Complex.one_re]
  · change mass y + mass b = 1
    rw [← mass_join,← tr]
    change (joint y b).trace.re = _
    rw [h.second_tr,Complex.one_re]
  · exact (cost_joint x a w).symm.le.trans h.capM
  · exact (cost_joint y b w).symm.le.trans h.capN
  · have hm := h.prior
    rw [marg_joint,marg_joint] at hm
    intro i j
    exact (marginalMat_apply x a i j).symm.trans
      ((congrArg (fun D => D i j) hm).trans (marginalMat_apply y b i j))
  · exact ⟨measure eq _ _, measure eq _ _, measure eq _ _, measure eq _ _⟩
  · dsimp only [g, Game.success, probability, joint]
    rw [born,born,ha,hd]

theorem Admissible.three (h : Admissible M N T e w) {d : ℝ} (opt : Optimal3 e d) :
    probability M N T ≤ (1+d)/2 := by
  obtain ⟨g,hg,sc,_⟩ := h.game
  rw [← sc,hg.valid.success_eq]
  linarith [opt.2 g hg.valid]

theorem Admissible.two (h : Admissible M N T e w) (dim : (marg M).rank ≤ 2)
    {d : ℝ} (opt : Optimal2 e d) : probability M N T ≤ (1+d)/2 := by
  obtain ⟨g,hg,sc,mg⟩ := h.game
  obtain ⟨K,_,f,hf,sd,card⟩ := hg.valid.compress
  rw [mg] at card
  rw [← sc,hg.valid.success_eq,← sd]
  linarith [opt.2 f hf (card.le.trans dim)]
end Density
end
end Light
end LightDensity

/-! ## 39. LightBorn -/
section LightBorn
/-! Readouts have ordinary positive matrix effects. This direction is
used to convert the sharp witnesses back to density matrices. -/
namespace Light
noncomputable section
open LinearMap
variable {B S O P E I J : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype P]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
namespace Density
open Game Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
omit [Fintype I] in
theorem rho_psd (x : I → E) : (rho x).PosSemidef := by
  change (gram ℂ x).PosSemidef
  exact posSemidef_gram _ _

theorem rho_trace (x : I → E) : (rho x).trace = ↑(mass x) := by
  simp only [rho,Matrix.trace,diag_apply,Lgram,of_apply,LinearMap.id_apply,mass,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x i)

def mix (A : Matrix I J ℂ) (x : I → E) (j : J) := ∑ i, A i j • x i

theorem tr_mix (x : I → E) (A : Matrix I J ℂ) :
    (rho x * (A * Aᴴ)).trace.re = mass (mix A x) := by
  have h : rho (mix A x) = Aᴴ * rho x * A := by
    ext i j
    rw [Matrix.mul_assoc]
    simp only [rho,Lgram,of_apply,Matrix.mul_apply,conjTranspose_apply,mix,LinearMap.id_apply,
      sum_inner,inner_smul_left,inner_sum,inner_smul_right,Finset.mul_sum,Complex.star_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [← tr,h,Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ,Matrix.mul_assoc]

variable [DecidableEq I]
abbrev Outputs (I O P : Type) := (O ⊕ P) ⊕ I

def rows (V : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (i : I) (j : J) := V (EuclideanSpace.basisFun I ℂ i) j

omit [DecidableEq I] in
theorem entry (V : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (z : EuclideanSpace ℂ I) (j : J) : V z j = ∑ i, rows V i j * z i := by
  let b := EuclideanSpace.basisFun I ℂ
  have eq : V z = ∑ i, z i • V (b i) := by
    conv_lhs => rw [← b.sum_repr z, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have eq' := congrArg (EuclideanSpace.proj j) eq
  rw [map_sum] at eq'
  refine eq'.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul]
  change z i * rows V i j = _
  exact mul_comm _ _

def hit (V : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ (Outputs I O P)) :
    Matrix I O ℂ := Matrix.of fun i j => rows V i (.inl (.inl j))

theorem hit_le (V : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ (Outputs I O P)) :
    (1 - hit V * (hit V)ᴴ).PosSemidef := by
  let A : Matrix I P ℂ := Matrix.of fun i j => rows V i (.inl (.inr j))
  let D : Matrix I I ℂ := Matrix.of fun i j => rows V i (.inr j)
  have eq : hit V * (hit V)ᴴ + (A * Aᴴ + D * Dᴴ) = 1 := by
    ext i j
    let b := EuclideanSpace.basisFun I ℂ
    have t := V.inner_map_map (b j) (b i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_sum_type, b.inner_eq_ite, add_assoc] at t
    simp only [eq_comm (a:=j)] at t
    simp only [Matrix.add_apply, Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply]
    exact t
  rw [← eq,add_sub_cancel_left]
  exact (posSemidef_self_mul_conjTranspose A).add (posSemidef_self_mul_conjTranspose D)

omit [DecidableEq I] in
theorem mix_hit (V : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ (Outputs I O P))
    {x : I → E} {u : O → E} {w : P → E}
    (h : ∀ p, V (column x p) =
      packed (column (joinR u w) p) (0 : EuclideanSpace ℂ I)) :
    mix (hit V) x = u := by
  funext j
  apply ext_inner_left ℂ
  intro v
  let p : StrongDual ℂ E := InnerProductSpace.toDualMap ℂ E v
  have a := entry V (column x p) (Sum.inl (Sum.inl j))
  rw [h] at a
  rw [mix,inner_sum]
  simp_rw [inner_smul_right]
  exact a.symm

variable [FiniteDimensional ℂ E]
theorem read_effect {x y : I → E} {u v : O → E} {w z : P → E}
    (h : Readout x y (joinR u w) (joinR v z)) :
    ∃ T : Matrix I I ℂ, T.PosSemidef ∧ (1-T).PosSemidef ∧
    (rho x * T).trace.re = mass u ∧ (rho y * T).trace.re = mass v := by
  obtain ⟨V,hV⟩ := h.full_isometry
  have hz {K : Type} [Fintype K] (a : K → E) : column a 0 = 0 := by ext; simp [column]
  have hx : mix (hit V) x = u := by
    refine mix_hit (w:=w) V ?_
    intro p
    simpa only [columns,LinearMap.coe_mk,AddHom.coe_mk,hz,add_zero] using hV (p,0)
  have hy : mix (hit V) y = v := by
    refine mix_hit (w:=z) V ?_
    intro p
    simpa only [columns,LinearMap.coe_mk,AddHom.coe_mk,hz,zero_add] using hV (0,p)
  exact ⟨_,posSemidef_self_mul_conjTranspose _,hit_le V,by rw [tr_mix,hx],by rw [tr_mix,hy]⟩

variable [DecidableEq B] [DecidableEq S] {g : Game B S O P E} {e : ℝ} {w : S → ℝ}

theorem matrices (h : EnergyGame g e w) :
    ∃ T : State B S, Admissible (joint g.x g.a) (joint g.y g.b) T e w ∧
      probability (joint g.x g.a) (joint g.y g.b) T = g.success := by
  have hg := h.valid
  obtain ⟨T,ht,hc,hx,hy⟩ := read_effect hg.out
  have nt (x : B → E) (a : S × B → E) (hm : mass x + mass a = 1) :
      (joint x a).trace = 1 := by
    rw [joint,rho_trace,mass_join,hm,Complex.ofReal_one]
  refine ⟨T,⟨rho_psd _,rho_psd _,nt _ _ hg.nx,nt _ _ hg.ny,ht,hc,?_,h.1,?_,?_⟩,?_⟩
  · rw [marg_joint,marg_joint]
    ext i j
    rw [marginalMat_apply,marginalMat_apply,hg.common]
  · rw [cost_joint]; exact h.2.2.2.1
  · rw [cost_joint]; exact h.2.2.2.2.1
  · change (joint g.x g.a * T).trace.re = mass g.u at hx
    change (joint g.y g.b * T).trace.re = mass g.v at hy
    rw [probability,mul_sub,mul_one, Matrix.trace_sub,Complex.sub_re, hx,hy,
      nt _ _ hg.ny,Complex.one_re,Game.success]
    linarith [hg.oy]

/-- Conventional density and effect statement with independent per-message caps. -/
theorem three_density (he : 0 ≤ e) :
    ∃ M N T : State (Fin 3) Unit, Admissible M N T e (fun _ => 1) ∧
    ∀ {B S : Type} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
      (X Y D : State B S) (costs : S → ℝ), Admissible X Y D e costs →
        probability X Y D ≤ probability M N T := by
  obtain ⟨g,hg,best⟩ := energy_three he
  obtain ⟨T,adm,p⟩ := matrices hg
  refine ⟨_,_,T,adm,?_⟩
  intro B S _ _ _ _ X Y D costs h
  obtain ⟨f,hf,sc,prior⟩ := h.game
  rw [p,← sc]
  exact best f costs hf


/-- Conventional density and effect statement with independent per-message caps. -/
theorem two_density (he : 0 ≤ e) :
    ∃ M N T : State (Fin 2) Unit, Admissible M N T e (fun _ => 1) ∧
    ∀ {B S : Type} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
      (X Y D : State B S) (costs : S → ℝ), Admissible X Y D e costs →
        (marg X).rank ≤ 2 → probability X Y D ≤ probability M N T := by
  obtain ⟨g,hg,best⟩ := energy_two he
  obtain ⟨T,adm,p⟩ := matrices hg
  refine ⟨_,_,T,adm,?_⟩
  intro B S _ _ _ _ X Y D costs h dim
  obtain ⟨f,hf,sc,prior⟩ := h.game
  rw [p,← sc]
  exact best f costs hf (by rw [prior]; exact dim)

end Density
end
end Light
end LightBorn

/-! ## 40. LightRecord -/
section LightRecord
/-! Direct statements of sharpness in density-matrix language.
The parameter v below is a probability, rather than a trace distance. -/
namespace Light.Density
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
noncomputable section
variable {e r d : ℝ}


def Sharp3 (e v : ℝ) : Prop :=
  (∃ M N T : State (Fin 3) Unit, Admissible M N T e (fun _ => 1) ∧ probability M N T = v) ∧
  ∀ {B S : Type} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (X Y D : State B S) (costs : S → ℝ), Admissible X Y D e costs →
    probability X Y D ≤ v

theorem sharp3 (h : Optimal3 e d) : Sharp3 e ((1+d)/2) := by
  obtain ⟨a,ha,sc⟩ := h.1
  obtain ⟨T,adm,p⟩ := matrices ha.unit
  refine ⟨⟨_,_,T,adm,?_⟩,?_⟩
  · rw [p,ha.success_eq,sc]
  · intro B S _ _ _ _ X Y D costs hx
    exact hx.three h

theorem three_formula (he : 0 ≤ e) (hl : e ≤ threeLimit) (hr : atBest threeAt e r) :
    Sharp3 e ((1 + threeAt e r)/2) :=
  sharp3 (optimum_three he hl hr)

theorem three_threshold (he : 0 ≤ e) : Sharp3 e 1 ↔ threeLimit ≤ e := by
  constructor
  · rintro ⟨⟨M,N,T,h,score⟩,_⟩
    obtain ⟨f,hf,sc,_⟩ := h.game
    by_contra! hl
    obtain ⟨s,hs,hu,hb⟩ := hf.valid.three_upper he hl.le
    linarith [three_lt_one he hl hs hu,hf.valid.success_eq]
  · intro hl
    simpa only [show ((1:ℝ)+1)/2 = 1 by norm_num] using sharp3 (plateau_three hl)


def Sharp2 (e v : ℝ) : Prop :=
  (∃ M N T : State (Fin 2) Unit, Admissible M N T e (fun _ => 1) ∧ probability M N T = v) ∧
  ∀ {B S : Type} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (X Y D : State B S) (costs : S → ℝ), Admissible X Y D e costs →
    (marg X).rank ≤ 2 → probability X Y D ≤ v

theorem sharp2 (h : Optimal2 e d) : Sharp2 e ((1+d)/2) := by
  obtain ⟨a,ha,sc⟩ := h.1
  obtain ⟨T,adm,p⟩ := matrices ha.unit
  refine ⟨⟨_,_,T,adm,?_⟩,?_⟩
  · rw [p,ha.success_eq,sc]
  · intro B S _ _ _ _ X Y D costs hx dim
    exact hx.two dim h

theorem two_formula (he : 0 ≤ e) (hl : e ≤ twoLimit) (hr : atBest twoAt e r) :
    Sharp2 e ((1 + twoAt e r)/2) :=
  sharp2 (optimum_two he hl hr)

theorem two_threshold (he : 0 ≤ e) : Sharp2 e 1 ↔ twoLimit ≤ e := by
  constructor
  · rintro ⟨⟨M,N,T,h,score⟩,_⟩
    obtain ⟨f,hf,sc,_⟩ := h.game
    by_contra! hl
    obtain ⟨s,hs,hu,hb⟩ := hf.valid.two_upper (by simp) he hl.le
    linarith [two_lt_one he hl hs hu,hf.valid.success_eq]
  · intro hl
    simpa only [show ((1:ℝ)+1)/2 = 1 by norm_num] using sharp2 (plateau_two hl)

theorem separation (he : 0 < e) (hu : e < twoLimit) :
    ∃ u v, Sharp2 e u ∧ Sharp3 e v ∧ u < v := by
  obtain ⟨a,b,ha,hb,hab⟩ := exact_gap he hu
  exact ⟨_,_,sharp2 ha,sharp3 hb,by linarith⟩

theorem at_quarter :
    Sharp3 (1/4) (19/20) ∧ ∃ u, Sharp2 (1/4) u ∧
    0.938085322226523572437192 < u ∧ u < 0.9380853222265235724371925 := by
  obtain ⟨d,h,low,high⟩ := quarter_two
  exact ⟨by convert sharp3 quarter_three using 1; norm_num,_,sharp2 h,low,high⟩
end
end Light.Density
end LightRecord

/-! ## 41. LightFlag -/
section LightFlag
/-! Shared fair flag with opposite input expenditures on the branches.
The two branches each have a two-level receiver. The classical flag is
available at both ends, outside that receiver, and costs one extra bit.
This file asserts a flagged protocol and its exact averages, not a bound
on the Schmidt number of arbitrary mixed states. -/
namespace Light
noncomputable section
namespace Flag
open Sim

abbrev Branch := Game (Fin 2) Unit (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin 2))

private def shell (s t : ℝ) : Fin 2 → F := ![amp 0 s,amp 1 t]
private def pulse (a : ℝ) : Unit × Fin 2 → F := fun i => ![0,amp 0 a] i.2

private theorem shell_mass (s t : ℝ) : mass (shell s t) = s^2 + t^2 := by
  simp [mass, shell, Fin.sum_univ_two, norm_amp]

private theorem pulse_mass (a : ℝ) : mass (pulse a) = a^2 := by
  simp [mass, pulse, Fintype.sum_prod_type, Fin.sum_univ_two, norm_amp]

private theorem incorr (s t x y a b : ℝ) (L : Op) :
    corr (joinR (shell s t) (pulse a)) (joinR (shell x y) (pulse b)) L =
      resp L (s*x+a*b) (t*y) := by
  simp [corr, joinR, shell, pulse, Fintype.sum_prod_type, Fintype.sum_sum_type,
    Fin.sum_univ_two, corr_amp, resp]
  ring

private theorem outcorr (s t x y u v w z : ℝ) (L : Op) :
    corr (joinR (shell s t) (shell u v)) (joinR (shell x y) (shell w z)) L =
      resp L (s*x+u*w) (t*y+v*z) := by
  simp [corr, joinR, shell, Fintype.sum_sum_type, Fin.sum_univ_two, corr_amp, resp]
  ring

private theorem meters {e r s t a b x y z w : ℝ}
    (hs : s^2 = 1-e-r) (ha : a^2 = e+r) (hb : b^2 = e-r)
    (hx : x^2 + z^2 = 1) (hy : y^2 + w^2 = 1-2*r) (hxy : x*y+z*w = s^2-a*b) :
    Readout (joinR (shell s 0) (pulse a)) (joinR (shell s t) (pulse (-b)))
      (joinR (shell x 0) (shell z 0)) (joinR (shell y 0) (shell w t)) := by
  constructor <;> intro L <;> rw [incorr,outcorr] <;> congr 1 <;> linarith

/-- The two-level construction at *unequal* costs e+r and e-r.
The two columns have a common receiver marginal. The flag component of
the second input always goes to the second decision. -/
theorem branch {e r : ℝ} (he : 0 ≤ e) (hl : e ≤ 1/2) (hr : 0 ≤ r) (hre : r ≤ e) :
    ∃ g : Branch, g.Valid (e+r) ∧ mass g.a = e+r ∧ mass g.b = e-r ∧
      g.distance = threeAt e r := by
  let s := Real.sqrt (1-e-r)
  let t := Real.sqrt (2*r)
  let a := Real.sqrt (e+r)
  let b := Real.sqrt (e-r)
  have hs : s^2 = 1-e-r := Real.sq_sqrt (by linarith)
  have ht : t^2 = 2*r := Real.sq_sqrt (by linarith)
  have ha : a^2 = e+r := Real.sq_sqrt (by linarith)
  have hb : b^2 = e-r := Real.sq_sqrt (by linarith)
  have hk : a*b = Real.sqrt (e^2-r^2) := by
    unfold a b
    rw [← Real.sqrt_mul (by linarith : 0 ≤ e+r)]
    congr 1
    ring
  have hgram : (s^2-a*b)^2 ≤ 1*(1-2*r) := by
    have hm : 1*(1-2*r) = (s^2+a^2)*(s^2+b^2) := by rw [hs,ha,hb]; ring
    rw [hm]
    nlinarith only [sq_nonneg (s*a+s*b)]
  obtain ⟨x,y,z,w,hx,hy,hxy,hd⟩ := pure_meter (by linarith) (by linarith) (by linarith) hgram
  refine ⟨⟨shell s 0,shell s t,pulse a,pulse (-b),shell x 0,shell y 0,shell z 0,shell w t⟩,
    ⟨?_,?_,?_,?_,?_,meters hs ha hb hx hy hxy⟩,?_,?_,?_⟩
  · simp [shell_mass,pulse_mass]; linarith
  · simp [shell_mass,pulse_mass]; linarith
  · simp only [pulse_mass,ha,le_refl]
  · simp [pulse_mass]; linarith
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Game.marginal,shell,pulse,inner_amp,Complex.ext_iff,-inner_self_eq_norm_sq_to_K]
    linarith
  · exact (pulse_mass a).trans ha
  · simp [pulse_mass,hb]
  · rw [show (1-(1-2*r))/2 = r by ring, show (1+(1-2*r))/2 = 1-r by ring,hs,hk] at hd
    simpa [Game.distance,shell_mass,threeAt] using hd


/-- Relabel both the preparation and the answer in the second branch. -/
def swap (g : Branch) : Branch :=
  ⟨g.y,g.x,g.b,g.a,g.z,g.w,g.v,g.u⟩

theorem swap_valid {g : Branch} {c : ℝ} (h : g.Valid c) :
    (swap g).Valid c := by
  refine ⟨h.ny,h.nx,h.ay,h.ax,fun i j => (h.common i j).symm,?_⟩
  have hxx := h.out.xx
  have hyy := h.out.yy
  have hxy := h.out.xy
  have hyx := h.out.yx
  constructor <;> intro L
  · change corr g.right g.right L = _
    rw [hyy]
    simp only [swap,Game.posOut,Game.negOut,corr_join,add_comm]
  · change corr g.left g.left L = _
    rw [hxx]
    simp only [swap,Game.posOut,Game.negOut,corr_join,add_comm]
  · change corr g.right g.left L = _
    rw [hyx]
    simp only [swap,Game.posOut,Game.negOut,corr_join,add_comm]
  · change corr g.left g.right L = _
    rw [hxy]
    simp only [swap,Game.posOut,Game.negOut,corr_join,add_comm]

theorem swap_distance {g : Branch} {c : ℝ} (h : g.Valid c) :
    (swap g).distance = g.distance := by
  simp only [swap,Game.distance]
  linarith [h.ox,h.oy]

/-- The parties know a fair bit and use the corresponding branch.
The two conditional mean costs and the average distance are exact.
Positive r necessarily spends more than e on one input in each branch. -/
theorem fair {e r : ℝ} (he : 0 ≤ e) (hl : e ≤ 1/2) (hr : 0 ≤ r) (hre : r ≤ e) :
    ∃ g : Branch, g.Valid (e+r) ∧ (swap g).Valid (e+r) ∧
      mass g.a = e+r ∧ mass g.b = e-r ∧
      (mass g.a + mass (swap g).a)/2 = e ∧
      (mass g.b + mass (swap g).b)/2 = e ∧
      (g.distance + (swap g).distance)/2 = threeAt e r ∧
      (0 < r → ¬g.Valid e ∧ ¬(swap g).Valid e) := by
  obtain ⟨g,hg,ha,hb,hd⟩ := branch he hl hr hre
  refine ⟨g,hg,swap_valid hg,ha,hb,?_,?_,?_,?_⟩
  · simp only [swap,ha,hb]; ring
  · simp only [swap,ha,hb]; ring
  · rw [swap_distance hg, hd]; ring
  · intro hr'
    constructor
    · intro h
      linarith [h.ax]
    · intro h
      have hb' : mass g.a ≤ e := h.ay
      linarith

/-- Exact example. The conditional costs are 0.40 and 0.10, with
the order reversed in the other branch. The fair-bit success is 95%. -/
theorem quarter :
    ∃ g : Branch, g.Valid (2/5) ∧ (swap g).Valid (2/5) ∧
      mass g.a = 2/5 ∧ mass g.b = 1/10 ∧
      (mass g.a + mass (swap g).a)/2 = 1/4 ∧
      (mass g.b + mass (swap g).b)/2 = 1/4 ∧
      (1 + (g.distance + (swap g).distance)/2)/2 = 19/20 ∧
      ¬g.Valid (1/4) ∧ ¬(swap g).Valid (1/4) := by
  obtain ⟨g,hg,hs,ha,hb,h1,h2,hd,hv⟩ :=
    fair (e := 1/4) (r := 3/20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1:ℝ)/4 + 3/20 = 2/5 by norm_num] at hg hs ha
  refine ⟨g,hg,hs,ha,?_,h1,h2,?_,hv (by norm_num)⟩
  · rw [hb]; norm_num
  · rw [hd,three_quarter_attains]; norm_num

end Flag
end
end Light
end LightFlag

/-! ## 42. LightConflict -/
section LightConflict
/-!
A separation of two tasks at quarter energy. We allow randomized classical
decisions on any finite outcome lists. For the error-free task a nonzero
chance of answering at an outcome requires one of its probabilities to vanish.
-/
namespace Light
noncomputable section

variable {J : Type} [Fintype J] {P Q : J → ℝ} {r : ℝ}

/-- Probability of success if j is decoded as message zero with chance g j. -/
def guessRate (P Q g : J → ℝ) : ℝ := (∑ j, (g j*P j+(1-g j)*Q j))/2

/-- Probability of making a declaration if j leads to a declaration with chance w j. -/
def answerRate (P Q w : J → ℝ) : ℝ := (∑ j, w j*(P j+Q j))/2

def NoErrors (P Q w : J → ℝ) : Prop :=
  ∀ j, 0 ≤ w j ∧ w j ≤ 1 ∧ (w j = 0 ∨ P j = 0 ∨ Q j = 0)

theorem Criterion.guess_bound (hc : Criterion (1/4) r P Q) (hr : 0 ≤ r) (hu : r ≤ 1/4)
    (g : J → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1) :
    2*guessRate P Q g - 1 ≤ threeAt (1/4) r := by
  obtain ⟨_,_,hP,hQ,p,q,hp,hq,sp,sq,h⟩ := hc
  let u : J → ℝ := fun j => g j*p j+(1-g j)*q j
  let v : J → ℝ := fun j => g j*q j+(1-g j)*p j
  have u0 : ∀ j, 0 ≤ u j := fun j => add_nonneg (mul_nonneg (hg j).1 (hp j).1)
    (mul_nonneg (sub_nonneg.mpr (hg j).2) (hq j).1)
  have v0 : ∀ j, 0 ≤ v j := fun j => add_nonneg (mul_nonneg (hg j).1 (hq j).1)
    (mul_nonneg (sub_nonneg.mpr (hg j).2) (hp j).1)
  have hh : (1-1/4-r-Real.sqrt ((1/4)^2-r^2))^2 ≤ (∑ j, u j)*(∑ j, v j) := by
    have hf := three_overlap (by norm_num) quarter_lt_threeLimit.le hr hu
    apply (Real.le_sqrt hf (mul_nonneg (Finset.sum_nonneg fun i _ => u0 i)
      (Finset.sum_nonneg fun i _ => v0 i))).mp
    refine h.trans (le_trans ?_ (sum_sqrt_product u v u0 v0))
    apply Finset.sum_le_sum
    intro j _
    refine Real.sqrt_le_sqrt ?_
    unfold u v
    linarith only [mul_nonneg (mul_nonneg (hg j).1 (sub_nonneg.mpr (hg j).2))
      (sq_nonneg (p j-q j))]
  have huv : (∑ j, u j)+(∑ j, v j)=2*(1-r) := by
    rw [← Finset.sum_add_distrib]
    have eq : ∀ j, u j+v j = p j+q j := by intro j; unfold u v;ring
    simp only [eq,Finset.sum_add_distrib,sp,sq]
    ring
  have hscore : 2*guessRate P Q g ≤ (∑ j, u j)+2*r := by
    have ht : (∑ j, (g j*P j+(1-g j)*Q j)) ≤ ∑ j, (u j+(P j-p j)+(Q j-q j)) := by
      apply Finset.sum_le_sum
      intro j _
      unfold u
      linarith only [mul_nonneg (sub_nonneg.mpr (hg j).2) (sub_nonneg.mpr (hp j).2),
        mul_nonneg (hg j).1 (sub_nonneg.mpr (hq j).2)]
    unfold guessRate
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hP,hQ,sp,sq] at ht ⊢
    linarith only [ht]
  have hu' : (∑ j, u j)-(1-r) ≤
      Real.sqrt ((1-r)^2-(1-1/4-r-Real.sqrt ((1/4)^2-r^2))^2) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hh,congrArg (fun x => x*(∑ j, u j)) huv]
  unfold threeAt
  linarith only [hu',hscore]

theorem Criterion.answer_bound (hc : Criterion (1/4) r P Q)
    (w : J → ℝ) (hw : NoErrors P Q w) :
    answerRate P Q w ≤ 1/4+r+Real.sqrt ((1/4)^2-r^2) := by
  obtain ⟨_,_,hP,hQ,p,q,hp,hq,_,_,h⟩ := hc
  have he : (∑ j, w j*(P j+Q j)) + 2*(∑ j, Real.sqrt (p j*q j)) ≤
      (∑ j, P j)+(∑ j, Q j) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨_,hw1,hz⟩ := hw j
    have hp0 := (hp j).1
    have hq0 := (hq j).1
    have hp1 := (hp j).2
    have hq1 := (hq j).2
    have hsum : 0 ≤ P j+Q j := by linarith
    rcases hz with hz|hz|hz
    · have hj : Real.sqrt (p j*q j) ≤ (p j+q j)/2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith,by nlinarith [sq_nonneg (p j-q j)]⟩
      rw [hz,zero_mul]
      linarith
    · rw [show p j=0 by linarith,zero_mul,Real.sqrt_zero,mul_zero,add_zero]
      exact mul_le_of_le_one_left hsum hw1
    · rw [show q j=0 by linarith,mul_zero,Real.sqrt_zero,mul_zero,add_zero]
      exact mul_le_of_le_one_left hsum hw1
  unfold answerRate
  linarith only [h,hP,hQ,he]



variable {Y : Type} {U V : Y → J → ℝ}

theorem Possible.guess_quarter (h : Possible (1/4) U V) (x : Y)
    (g : J → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1) :
    guessRate (U x) (V x) g ≤ 19/20 := by
  obtain ⟨r,hr,hu,hc⟩ := (probability_criterion (by norm_num) quarter_lt_threeLimit.le).mp h
  linarith only [(hc x).guess_bound hr hu g hg,three_quarter_upper hr hu]

theorem Possible.answer_quarter (h : Possible (1/4) U V) (y : Y)
    (w : J → ℝ) (hw : NoErrors (U y) (V y) w) :
    answerRate (U y) (V y) w ≤ (1+Real.sqrt 2)/4 := by
  obtain ⟨r,hr,hu,hc⟩ := (probability_criterion (by norm_num) quarter_lt_threeLimit.le).mp h
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ (1/4)^2-r^2 by nlinarith)
  have hb : r+Real.sqrt ((1/4)^2-r^2) ≤ Real.sqrt 2/4 := by
    nlinarith only [hs, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2,
      sq_nonneg (r-Real.sqrt ((1/4)^2-r^2))]
  linarith only [(hc y).answer_bound w hw,hb]

/-- At maximum guessing success, the error-free declaration probability
is at most 3/5, strictly below its own optimum. -/
theorem Possible.conflict_bound (h : Possible (1/4) U V) (x y : Y)
    (g w : J → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1)
    (hw : NoErrors (U y) (V y) w) (hx : 19/20 ≤ guessRate (U x) (V x) g) :
    answerRate (U y) (V y) w ≤ 3/5 := by
  obtain ⟨r,hr,hu,hc⟩ := (probability_criterion (by norm_num) quarter_lt_threeLimit.le).mp h
  have hi : 9/10 ≤ threeAt (1/4) r := by
    linarith only [hx,(hc x).guess_bound hr hu g hg]
  have he : r = 3/20 := three_quarter_unique ⟨hr,hu,fun _ hs hse =>
    (three_quarter_upper hs hse).trans hi⟩
  have hy := (hc y).answer_bound w hw
  rw [he,show (1/4:ℝ)^2-(3/20)^2=(1/5)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/5)] at hy
  linarith only [hy]

theorem Possible.conflict (h : Possible (1/4) U V) (x y : Y)
    (g w : J → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1)
    (hw : NoErrors (U y) (V y) w) :
    ¬(19/20 ≤ guessRate (U x) (V x) g ∧ (1+Real.sqrt 2)/4 ≤ answerRate (U y) (V y) w) := by
  rintro ⟨hx,hy⟩
  have hlt : 3/5 < (1+Real.sqrt 2)/4 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  exact (hlt.trans_le hy).not_ge (h.conflict_bound x y g w hg hw hx)


/-- Fin 3 indexes a zero decision, a one decision, or no declaration. -/
def forcedP : Fin 3 → ℝ := ![19/20,1/20,0]
def forcedQ : Fin 3 → ℝ := ![1/20,19/20,0]
def carefulP (a : ℝ) : Fin 3 → ℝ := ![a,0,1-a]
def carefulQ (a : ℝ) : Fin 3 → ℝ := ![0,a,1-a]

private theorem forced_criterion : Criterion (1/4) (3/20) forcedP forcedQ := by
  refine ⟨?_,?_,?_,?_,![4/5,1/20,0],![1/20,4/5,0],?_,?_,?_,?_,?_⟩
  · intro j; fin_cases j <;> norm_num [forcedP]
  · intro j; fin_cases j <;> norm_num [forcedQ]
  · norm_num [forcedP,Fin.sum_univ_three]
  · norm_num [forcedQ,Fin.sum_univ_three]
  · intro j; fin_cases j <;> norm_num [forcedP]
  · intro j; fin_cases j <;> norm_num [forcedQ]
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
  · have hs : Real.sqrt (1/25) = 1/5 := by
      rw [show (1/25:ℝ) = (1/5)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/5)]
    norm_num [Fin.sum_univ_three,hs]

private theorem careful_criterion {a : ℝ} (hr : 0 ≤ r) (ha : r ≤ a) (hu : a ≤ 1)
    (hh : a ≤ 1/4+r+Real.sqrt ((1/4)^2-r^2)) :
    Criterion (1/4) r (carefulP a) (carefulQ a) := by
  have h0 := hr.trans ha
  refine ⟨?_,?_,?_,?_,![a-r,0,1-a],![0,a-r,1-a],?_,?_,?_,?_,?_⟩
  · intro j; fin_cases j <;> norm_num [carefulP] <;> linarith
  · intro j; fin_cases j <;> norm_num [carefulQ] <;> linarith
  · norm_num [carefulP,Fin.sum_univ_three]
  · norm_num [carefulQ,Fin.sum_univ_three]
  · intro j; fin_cases j <;> constructor <;> norm_num [carefulP] <;> linarith
  · intro j; fin_cases j <;> constructor <;> norm_num [carefulQ] <;> linarith
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
    rw [← pow_two,Real.sqrt_sq (sub_nonneg.mpr hu)]
    linarith only [hh]

theorem possible_forced :
    Possible (1/4) (fun _ : Unit => forcedP) (fun _ => forcedQ) :=
  (probability_criterion (by norm_num) quarter_lt_threeLimit.le).mpr
    ⟨3/20,by norm_num,by norm_num,fun _ => forced_criterion⟩

theorem possible_careful :
    Possible (1/4) (fun _ : Unit => carefulP ((1+Real.sqrt 2)/4))
      (fun _ => carefulQ ((1+Real.sqrt 2)/4)) := by
  let r := Real.sqrt 2/8
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hr : 0 ≤ r := by unfold r; positivity
  have hu : r ≤ 1/4 := by unfold r; nlinarith
  refine (probability_criterion (by norm_num) quarter_lt_threeLimit.le).mpr
    ⟨r,hr,hu,fun _ => careful_criterion hr (by unfold r; linarith [Real.sqrt_nonneg 2])
      (by nlinarith) ?_⟩
  rw [show (1/4:ℝ)^2-r^2=r^2 by unfold r; nlinarith,Real.sqrt_sq hr]
  unfold r
  linarith



def testP (a : ℝ) (setting : Bool) := if setting then carefulP a else forcedP
def testQ (a : ℝ) (setting : Bool) := if setting then carefulQ a else forcedQ

theorem possible_joint_sixty : Possible (1/4) (testP (3/5)) (testQ (3/5)) := by
  refine (probability_criterion (by norm_num) quarter_lt_threeLimit.le).mpr
    ⟨3/20,by norm_num,by norm_num,?_⟩
  intro setting
  cases setting
  · exact forced_criterion
  · apply careful_criterion (by norm_num) (by norm_num) (by norm_num)
    rw [show (1/4:ℝ)^2-(3/20)^2=(1/5)^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/5)]
    norm_num

def decideZero : Fin 3 → ℝ := ![1,0,0]
def declaring : Fin 3 → ℝ := ![1,1,0]

theorem forced_scores : (∀ j, 0 ≤ decideZero j ∧ decideZero j ≤ 1) ∧
    guessRate forcedP forcedQ decideZero = 19/20 := by
  constructor
  · intro j;fin_cases j <;> norm_num [decideZero]
  · norm_num [guessRate,forcedP,forcedQ,decideZero,Fin.sum_univ_three]

theorem careful_scores (a : ℝ) :
    NoErrors (carefulP a) (carefulQ a) declaring ∧
      answerRate (carefulP a) (carefulQ a) declaring = a := by
  constructor
  · intro j; fin_cases j <;> norm_num [NoErrors,carefulP,carefulQ,declaring]
  · norm_num [answerRate,carefulP,carefulQ,declaring,Fin.sum_univ_three]

theorem incompatible_quarter :
    ¬ Possible (1/4) (testP ((1+Real.sqrt 2)/4)) (testQ ((1+Real.sqrt 2)/4)) := by
  intro h
  exact h.conflict false true decideZero declaring forced_scores.1
    (careful_scores _).1 ⟨forced_scores.2.ge,(careful_scores _).2.ge⟩

end
end Light
end LightConflict

/-! ## 43. LightClosed -/
section LightClosed
/-!
# Closure of all families of finite outcome laws

The retained arrays for one setting live in a compact box. Project them
out, intersect the resulting closed conditions over all settings, and
only then project out the common scalar. The setting type is arbitrary.
Pointwise convergence is sufficient and the strategy dimensions may vary.
-/
noncomputable section
namespace Light
open Set Filter Topology
variable {Y J X : Type} [Fintype J] [TopologicalSpace X] {e : ℝ}

private theorem closed_and {p q : X → Prop} (hp : IsClosed {x | p x})
    (hq : IsClosed {x | q x}) : IsClosed {x | p x ∧ q x} :=
  hp.inter hq

private theorem closed_forall {I : Type} {p : X → I → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

private theorem closed_exists {K : Type} [TopologicalSpace K] [CompactSpace K]
    {p : X → K → Prop} (h : IsClosed {z : X × K | p z.1 z.2}) :
    IsClosed {x | ∃ k, p x k} := by
  have heq : {x | ∃ k, p x k} = Prod.fst '' {z : X × K | p z.1 z.2} := by
    ext x
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨(x,k),hk,rfl⟩
    · rintro ⟨⟨u,v⟩,hu,rfl⟩
      exact ⟨v,hu⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ h

private def Good (P Q : J → ℝ) : Prop :=
  (∀ j, 0 ≤ P j) ∧ (∀ j, 0 ≤ Q j) ∧ (∑ j, P j) = 1 ∧ (∑ j, Q j) = 1

private theorem good_closed {P Q : X → J → ℝ} (hP : ∀ j, Continuous fun x => P x j)
    (hQ : ∀ j, Continuous fun x => Q x j) : IsClosed {x | Good (P x) (Q x)} := by
  unfold Good
  refine closed_and (closed_forall fun j => isClosed_le continuous_const (hP j)) ?_
  refine closed_and (closed_forall fun j => isClosed_le continuous_const (hQ j)) ?_
  exact closed_and
    (isClosed_eq (continuous_finsetSum _ fun i _ => hP i) continuous_const)
    (isClosed_eq (continuous_finsetSum _ fun i _ => hQ i) continuous_const)

private abbrev Row (J : Type) := J → Set.Icc (0 : ℝ) 1

private def Retain (e r : ℝ) (P Q : J → ℝ) (w : Row J × Row J) : Prop :=
  (∀ j, (w.1 j : ℝ) ≤ P j) ∧ (∀ j, (w.2 j : ℝ) ≤ Q j) ∧
    (∑ j, (w.1 j : ℝ)) = 1-r ∧ (∑ j, (w.2 j : ℝ)) = 1-r ∧
    1-e-r-Real.sqrt (e^2-r^2) ≤ ∑ j, Real.sqrt ((w.1 j : ℝ)*(w.2 j : ℝ))

private theorem criterion_box (r : ℝ) (P Q : J → ℝ) :
    Criterion e r P Q ↔ Good P Q ∧ ∃ w, Retain e r P Q w := by
  constructor
  · rintro ⟨hp,hq,hP,hQ,p,q,hp',hq',hs,ht,hu⟩
    have hp1 (j : J) : p j ≤ 1 := by
      rw [← hP]
      exact (hp' j).2.trans (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j))
    have hq1 (j : J) : q j ≤ 1 := by
      rw [← hQ]
      exact (hq' j).2.trans (Finset.single_le_sum (fun k _ => hq k) (Finset.mem_univ j))
    refine ⟨⟨hp,hq,hP,hQ⟩, (fun j => ⟨p j,(hp' j).1,hp1 j⟩, fun j => ⟨q j,(hq' j).1,hq1 j⟩),
      fun j => (hp' j).2, fun j => (hq' j).2, hs, ht, hu⟩
  · rintro ⟨⟨hp,hq,hP,hQ⟩,w,hw,hw',hs,ht,hu⟩
    exact ⟨hp,hq,hP,hQ,fun j => w.1 j,fun j => w.2 j,
      fun j => ⟨(w.1 j).property.1,hw j⟩, fun j => ⟨(w.2 j).property.1,hw' j⟩,hs,ht,hu⟩

/-- The one-setting criterion varies in its common scalar as well as
the output laws. The retained witness may depend on the setting. -/
theorem closed_criterion (e : ℝ) {r : X → ℝ} {P Q : X → J → ℝ}
    (hr : Continuous r) (hP : ∀ j, Continuous fun x => P x j)
    (hQ : ∀ j, Continuous fun x => Q x j) :
    IsClosed {x | Criterion e (r x) (P x) (Q x)} := by
  simp only [criterion_box]
  refine closed_and (good_closed hP hQ) ?_
  apply closed_exists
  have h1 (j : J) : Continuous (fun z : X × (Row J × Row J) => (z.2.1 j : ℝ)) := by fun_prop
  have h2 (j : J) : Continuous (fun z : X × (Row J × Row J) => (z.2.2 j : ℝ)) := by fun_prop
  have hr' : Continuous (fun z : X × (Row J × Row J) => r z.1) := hr.comp continuous_fst
  unfold Retain
  refine closed_and (closed_forall fun j =>
    isClosed_le (h1 j) ((hP j).comp continuous_fst)) ?_
  refine closed_and (closed_forall fun j =>
    isClosed_le (h2 j) ((hQ j).comp continuous_fst)) ?_
  refine closed_and (isClosed_eq (continuous_finsetSum _ fun j _ => h1 j)
    (continuous_const.sub hr')) ?_
  refine closed_and (isClosed_eq (continuous_finsetSum _ fun j _ => h2 j)
    (continuous_const.sub hr')) ?_
  exact isClosed_le
    ((continuous_const.sub hr').sub ((continuous_const.sub (hr'.pow 2)).sqrt))
    (continuous_finsetSum _ fun j _ => ((h1 j).mul (h2 j)).sqrt)

private abbrev LawPair (Y J : Type) := (Y → J → ℝ) × (Y → J → ℝ)

/-- Below the three-level threshold the compact projection over r comes
outside the intersection over all settings. -/
theorem closed_possible_below (Y J : Type) [Fintype J] (he : 0 ≤ e) (hl : e ≤ threeLimit) :
    IsClosed {z : (Y → J → ℝ) × (Y → J → ℝ) | Possible e z.1 z.2} := by
  have eq : ∀ z : LawPair Y J, Possible e z.1 z.2 ↔
      ∃ r : Set.Icc 0 e, ∀ t, Criterion e r (z.1 t) (z.2 t) := by
    intro z
    rw [probability_criterion he hl]
    exact ⟨fun ⟨r,a,b,h⟩ => ⟨⟨r,a,b⟩,h⟩, fun ⟨r,h⟩ => ⟨r,r.property.1,r.property.2,h⟩⟩
  simp only [eq]
  apply closed_exists
  apply closed_forall
  intro t
  exact closed_criterion e (r := fun z : LawPair Y J × Set.Icc 0 e => (z.2 : ℝ))
    (P := fun z => z.1.1 t) (Q := fun z => z.1.2 t)
    (by fun_prop) (fun j => by fun_prop) (fun j => by fun_prop)

/-- Pointwise closedness holds for all nonnegative energy ceilings. -/
theorem closed_possible (Y J : Type) [Fintype J] (he : 0 ≤ e) :
    IsClosed {z : (Y → J → ℝ) × (Y → J → ℝ) | Possible e z.1 z.2} := by
  rcases le_total e threeLimit with hl|hl
  · exact closed_possible_below Y J he hl
  simp only [probability_above hl]
  apply closed_forall
  intro t
  exact good_closed (P := fun z : LawPair Y J => z.1 t) (Q := fun z => z.2 t)
    (fun j => by fun_prop) (fun j => by fun_prop)

/-- A pointwise limit of allowed strategies, even along a general
nontrivial filter, has one small realisation for every setting. -/
theorem pointwise_limit_small {A : Type*} {F : Filter A} [F.NeBot]
    {P Q : A → Y → J → ℝ} {p q : Y → J → ℝ} (he : 0 ≤ e)
    (h : ∀ᶠ i in F, Possible e (P i) (Q i))
    (hp : ∀ t j, Tendsto (fun i => P i t j) F (𝓝 (p t j)))
    (hq : ∀ t j, Tendsto (fun i => Q i t j) F (𝓝 (q t j))) :
    Realize (Fin 3) Unit (EuclideanSpace ℂ (Fin 2)) e p q := by
  have hp' : Tendsto P F (𝓝 p) := tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr (hp t)
  have hq' : Tendsto Q F (𝓝 q) := tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr (hq t)
  apply (all_outcomes he).mp
  exact (closed_possible Y J he).mem_of_tendsto (hp'.prodMk_nhds hq') h

end Light
end
end LightClosed

/-!
# Part II. Normal inputs, arbitrary Hilbert coordinates and trace-norm approximation

Start with Light.Inf.Inputs.approximation and Light.Inf.Inputs.score_approximation.
The sharp statements are Light.Inf.Wide3 and Light.Inf.Wide2 with three_levels
and two_levels. Laws and laws_iff_small allow arbitrary families of finite POVMs.
All files in the first part retain their original line numbers.
-/

/-! ## 44. IllOp -/
section IllOp
/-! Coordinates of bounded operators, with a Hilbert basis specified by
orthonormality and the resolution of the identity (Parseval formula). -/
namespace Light.Inf
noncomputable section
open scoped ComplexOrder ComplexConjugate

variable {I J : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An orthonormal family satisfying the weak resolution of the identity.
No separability or finite dimension requirement is imposed. -/
structure ONBasis (I : Type) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  vec : I → H
  orth : Orthonormal ℂ vec
  parseval : ∀ x y : H,
    HasSum (fun i => inner ℂ x (vec i) * inner ℂ (vec i) y) (inner ℂ x y)

/-- Symmetry and nonnegativity of the quadratic form. -/
def OpPositive (A : H →L[ℂ] H) : Prop :=
  (∀ x y : H, inner ℂ (A x) y = inner ℂ x (A y)) ∧
  ∀ x : H, 0 ≤ inner ℂ x (A x)

def coords (b : ONBasis I H) (A : H →L[ℂ] H) : Matrix I I ℂ :=
  Matrix.of fun i j => inner ℂ (b.vec i) (A (b.vec j))

theorem coords_psd (b : ONBasis I H) {A : H →L[ℂ] H} (h : OpPositive A) :
    (coords b A).PosSemidef := by
  constructor
  · refine Matrix.ext fun i j => ?_
    change conj (inner ℂ (b.vec j) (A (b.vec i))) = inner ℂ (b.vec i) (A (b.vec j))
    rw [inner_conj_symm, h.1]
  · intro z
    have hz := h.2 (z.linearCombination ℂ b.vec)
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner] at hz
    refine le_of_le_of_eq hz ?_
    simp only [Finsupp.sum, map_sum, map_smul, inner_sum, inner_smul_left, inner_smul_right,
      coords, Matrix.of_apply, Complex.star_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem coords_one [DecidableEq I] (b : ONBasis I H) :
    coords b 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.one_apply]
  exact (orthonormal_iff_ite.mp b.orth) i j

theorem coords_compl [DecidableEq I] (b : ONBasis I H) (T : H →L[ℂ] H) :
    coords b (1 - T) = 1 - coords b T := by
  conv_rhs => rw [← coords_one b]
  exact Matrix.ext fun i j => inner_sub_right (b.vec i) (b.vec j) (T (b.vec j))

theorem coords_sum [Fintype J] (b : ONBasis I H) (T : J → H →L[ℂ] H) :
    coords b (∑ j, T j) = ∑ j, coords b (T j) := by
  refine Matrix.ext fun i k => ?_
  have ev : (∑ j, T j) (b.vec k) = ∑ j, T j (b.vec k) :=
    map_sum (ContinuousLinearMap.apply ℂ H (b.vec k)) T Finset.univ
  simp only [coords, Matrix.of_apply, ev, inner_sum, Matrix.sum_apply]

variable [CompleteSpace H]

/-- Diagonal matrix entries of a product, with unconditional inner sums. -/
theorem coords_row (b : ONBasis I H) (M T : H →L[ℂ] H) (i : I) :
    HasSum (fun j => coords b M i j * coords b T j i)
      (inner ℂ (b.vec i) (M (T (b.vec i)))) := by
  simpa only [ContinuousLinearMap.adjoint_inner_left, coords, Matrix.of_apply] using
    b.parseval (ContinuousLinearMap.adjoint M (b.vec i)) (T (b.vec i))

/-- Equality of formal iterated sums. Summability of the outer trace is a
separate conclusion for normalised positive states and effects. -/
theorem coords_trace (b : ONBasis I H) (M T : H →L[ℂ] H) :
    ∑' i, ∑' j, coords b M i j * coords b T j i =
      ∑' i, inner ℂ (b.vec i) (M (T (b.vec i))) :=
  tsum_congr fun i => (coords_row b M T i).tsum_eq

end
end Light.Inf
end IllOp

/-! ## 45. IllTail -/
section IllTail
/-! Positivity and summability for sums of signal slices.
Only a pair of receiver coordinates at a time enters the summability proof. -/
namespace Light.Inf
open scoped ComplexOrder MatrixOrder

variable {I S : Type} {A : S → Matrix I I ℂ} {D : Matrix I I ℂ}

/-- A finite partial sum is dominated in the positive semidefinite order
by the entrywise sum. Neither index set needs to be countable. -/
theorem psd_tail (ha : ∀ s, (A s).PosSemidef)
    (h : ∀ i j, HasSum (fun s => A s i j) (D i j)) (u : Finset S) :
    (D - ∑ s ∈ u, A s).PosSemidef := by
  have hs : HasSum A D := Matrix.hasSum_iff.mpr h
  apply Matrix.le_iff.mp
  exact (hs.summable.sum_le_tsum u fun s _ => (ha s).nonneg).trans_eq hs.tsum_eq

/-- Diagonal summability and positivity of the two-coordinate compressions
give absolute summability of every entry. -/
theorem psd_entry_summable
    (ha : ∀ s, ∀ f : Fin 2 → I, ((A s).submatrix f f).PosSemidef)
    (hd : ∀ i, Summable (fun s => (A s i i).re)) (i j : I) :
    Summable (fun s => A s i j) := by
  refine Summable.of_norm_bounded ((hd i).add (hd j)) fun s => ?_
  let f : Fin 2 → I := ![i,j]
  obtain ⟨x,hx⟩ := Density.gram_factor _ (ha s f)
  change ‖(A s).submatrix f f 0 1‖ ≤
    ((A s).submatrix f f 0 0).re + ((A s).submatrix f f 1 1).re
  rw [← hx]
  change ‖inner ℂ (x 0) (x 1)‖ ≤ (inner ℂ (x 0) (x 0)).re + (inner ℂ (x 1) (x 1)).re
  apply (norm_inner_le_norm _ _).trans
  have ha0 : ‖x 0‖ ^ 2 = (inner ℂ (x 0) (x 0)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
  have ha1 : ‖x 1‖ ^ 2 = (inner ℂ (x 1) (x 1)).re := norm_sq_eq_re_inner (𝕜 := ℂ) _
  rw [← ha0,← ha1]
  nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]

end Light.Inf
end IllTail

/-! ## 46. IllBasis -/
section IllBasis
/-! The infinite model uses arbitrary orthonormal coordinate sets. Matrix positivity
means positivity on every finitely supported vector. The energy condition uses a
genuinely convergent expectation, including for unbounded weights. -/
noncomputable section
namespace Light.Inf
open Filter Topology Matrix Density
open scoped ComplexOrder
variable {I K B S J Y : Type}

def wt (M : Matrix I I ℂ) (i : I) := (M i i).re

structure Normal (M : Matrix I I ℂ) : Prop where
  psd : M.PosSemidef
  total : HasSum (wt M) 1

structure Effect [DecidableEq I] (T : Matrix I I ℂ) : Prop where
  pos : T.PosSemidef
  other : (1 - T).PosSemidef

def block (M : State B S) (s : S) : Matrix B B ℂ :=
  M.submatrix (fun i => Sum.inr (s,i)) (fun i => Sum.inr (s,i))

def prior (M : State B S) : Matrix B B ℂ := Matrix.of fun i j =>
  M (.inl i) (.inl j) + ∑' s, block M s i j

def used (M : State B S) (p : S × B) := wt M (.inr p)

structure Pair (M N : State B S) (e : ℝ) : Prop where
  first : Normal M
  second : Normal N
  same : prior M = prior N
  capM : ∑' p, used M p ≤ e
  capN : ∑' p, used N p ≤ e

def Energy (M : State B S) (w : S → ℝ) (e : ℝ) : Prop :=
  ∃ u, HasSum (fun p : S × B => w p.1 * used M p) u ∧ u ≤ e

/-- Basis coordinates of the ordinary trace of M T. Convergence of both
sums is proved below, without an absolute double-sum assumption. -/
def expect (M T : Matrix I I ℂ) := ∑' i, ∑' j, M i j * T j i
def chance (M T : Matrix I I ℂ) := (expect M T).re
def score [DecidableEq I] (M N T : Matrix I I ℂ) :=
  (chance M T + chance N (1 - T))/2

def RankTwo (D : Matrix B B ℂ) : Prop :=
  ∀ b : Finset B, (D.submatrix (fun i : b => i.val) (fun i : b => i.val)).rank ≤ 2

variable {M : Matrix I I ℂ} {X Z : State B S} {e : ℝ}

theorem Normal.nn (h : Normal M) (i : I) : 0 ≤ wt M i :=
  (Complex.nonneg_iff.mp (h.psd.diag_nonneg (i := i))).1

theorem Normal.le (h : Normal M) (a : Finset I) : ∑ i ∈ a, wt M i ≤ 1 := by
  simpa only [h.total.tsum_eq] using
    h.total.summable.sum_le_tsum a (fun i _ => h.nn i)

theorem Normal.exc (h : Normal X) : Summable (used X) :=
  h.total.summable.comp_injective Sum.inr_injective

theorem Normal.cap (h : Normal X) {w : S → ℝ} (gap : ∀ s, 1 ≤ w s)
    (hc : Energy X w e) : ∑' p, used X p ≤ e := by
  obtain ⟨u,hu,hue⟩ := hc
  have hw : ∀ p : S × B, used X p ≤ w p.1 * used X p :=
    fun p => le_mul_of_one_le_left (h.nn _) (gap p.1)
  exact (h.exc.tsum_le_tsum hw hu.summable).trans (hu.tsum_eq.le.trans hue)

theorem from_energy (hx : Normal X) (hz : Normal Z) (eq : prior X = prior Z)
    {w : S → ℝ} (gap : ∀ s, 1 ≤ w s) (cx : Energy X w e) (cz : Energy Z w e) :
    Pair X Z e :=
  ⟨hx,hz,eq,hx.cap gap cx,hz.cap gap cz⟩

theorem Pair.nonneg (h : Pair X Z e) : 0 ≤ e :=
  (tsum_nonneg (fun p => show 0 ≤ used X p from h.first.nn _)).trans h.capM

theorem Normal.entry (h : Normal X) (i j : B) :
    Summable (fun s => block X s i j) := by
  apply psd_entry_summable (A := block X) (fun s f => (h.psd.submatrix _).submatrix f) _ i j
  intro b
  exact h.exc.comp_injective (i := fun s => (s,b)) (fun _ _ he => congrArg Prod.fst he)

theorem Normal.prior_total (h : Normal X) : HasSum (wt (prior X)) 1 := by
  have hv : Summable (fun i : B => wt X (.inl i)) :=
    h.total.summable.comp_injective Sum.inl_injective
  have he : Summable (fun p : B × S => used X (p.2,p.1)) :=
    h.exc.comp_injective (Equiv.prodComm B S).injective
  have hh : HasSum (fun i : B => ∑' s, used X (s,i)) (∑' p, used X p) :=
    by
      rw [← (Equiv.prodComm B S).tsum_eq (used X)]
      exact he.hasSum.prod_fiberwise (fun i => (he.prod_factor i).hasSum)
  have hs : (∑' i : B, wt X (.inl i)) + ∑' p, used X p = 1 :=
    (Summable.tsum_sum (f := wt X) hv h.exc).symm.trans h.total.tsum_eq
  have eq : wt (prior X) = (fun i : B => wt X (.inl i) + ∑' s, used X (s,i)) := by
    funext i
    simp only [wt,prior,of_apply,Complex.add_re,Complex.re_tsum (h.entry i i)]
    rfl
  rw [eq,← hs]
  exact hv.hasSum.add hh

theorem Normal.prior_psd (h : Normal X) : (prior X).PosSemidef := by
  let D : Matrix B B ℂ := Matrix.of fun i j => ∑' s, block X s i j
  have hn : (D - ∑ s ∈ (∅ : Finset S), block X s).PosSemidef :=
    psd_tail (fun s => h.psd.submatrix _) (fun i j => (h.entry i j).hasSum) ∅
  rw [Finset.sum_empty,sub_zero] at hn
  exact (h.psd.submatrix Sum.inl).add hn

theorem Normal.receiver (h : Normal X) : Normal (prior X) :=
  ⟨h.prior_psd, h.prior_total⟩

end Light.Inf
end
end IllBasis

/-! ## 47. IllCut -/
section IllCut
/-! Finite rectangles with the prior normalized on the receiver block. -/
noncomputable section
namespace Light.Inf
open Filter Topology Matrix Density
open scoped ComplexOrder
variable {I K B S J Y : Type}

abbrev Window (B S : Type) := Finset B × Finset S

def inc (w : Window B S) : Space w.1 w.2 ↪ Space B S :=
  let b : w.1 ↪ B := Function.Embedding.subtype _
  let s : w.2 ↪ S := Function.Embedding.subtype _
  b.sumMap (s.prodMap b)
def kept (w : Window B S) := Finset.univ.map (inc w)
def cut (X : State B S) (w : Window B S) : State w.1 w.2 :=
  X.submatrix (inc w) (inc w)
def rest (D : Matrix B B ℂ) (b : Finset B) := D.submatrix (fun i : b => i.val) (fun i : b => i.val)
def weight (D : Matrix B B ℂ) (b : Finset B) := ∑ i ∈ b, wt D i
def target (D : Matrix B B ℂ) (b : Finset B) := ((weight D b)⁻¹ : ℝ) • rest D b

theorem kept_cofinal : Tendsto (kept (B := B) (S := S)) atTop atTop := by
  apply tendsto_atTop.2
  intro u
  change ∀ᶠ w : Window B S in atTop, ∀ i ∈ u, i ∈ kept w
  apply (u.eventually_all).mpr
  intro i _
  cases i with
  | inl b =>
    filter_upwards [eventually_ge_atTop (({b},∅) : Window B S)] with w hw
    have hb : b ∈ w.1 := hw.1 (Finset.mem_singleton_self _)
    exact Finset.mem_map.mpr ⟨.inl ⟨b,hb⟩, Finset.mem_univ _, rfl⟩
  | inr p =>
    filter_upwards [eventually_ge_atTop (({p.2},{p.1}) : Window B S)] with w hw
    have hb : p.2 ∈ w.1 := hw.1 (Finset.mem_singleton_self _)
    have hs : p.1 ∈ w.2 := hw.2 (Finset.mem_singleton_self _)
    exact Finset.mem_map.mpr ⟨.inr (⟨p.1,hs⟩,⟨p.2,hb⟩), Finset.mem_univ _, rfl⟩

theorem rest_mass (D : Matrix B B ℂ) (b : Finset B) :
    (rest D b).trace.re = weight D b := by
  rw [trace,Complex.re_sum]
  exact Finset.sum_coe_sort _ (wt D)

theorem cut_mass (X : State B S) (w : Window B S) :
    (cut X w).trace.re = ∑ i ∈ kept w, wt X i := by
  rw [kept, Finset.sum_map, trace,Complex.re_sum]
  rfl

theorem cut_expect (X T : State B S) (w : Window B S) :
    (cut X w * cut T w).trace = ∑ i ∈ kept w, ∑ j ∈ kept w, X i j * T j i := by
  simp only [kept, Finset.sum_map, trace,diag_apply,Matrix.mul_apply,cut,Matrix.submatrix_apply]

theorem cut_compl [DecidableEq B] [DecidableEq S] (T : State B S) (w : Window B S) :
    cut (1-T) w = 1 - cut T w := by
  have h := submatrix_one (α := ℂ) (inc w) (inc w).injective
  unfold cut
  rw [submatrix_sub]
  exact congrArg (· - T.submatrix (inc w) (inc w)) h

variable {X : State B S} {D : Matrix B B ℂ}

theorem Normal.positive_windows (h : Normal D) :
    ∀ᶠ w : Window B S in atTop, 0 < weight D w.1 := by
  have hf : Tendsto (fun w : Window B S => w.1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ((b,∅) : Window B S)] with w hw
    exact hw.1
  have hm : Tendsto (weight D) atTop (𝓝 1) := h.total
  exact (hm.comp hf).eventually (lt_mem_nhds zero_lt_one)

theorem Normal.cut_limit (h : Normal X) :
    Tendsto (fun w => (cut X w).trace.re) atTop (𝓝 1) := by
  simp_rw [cut_mass]
  have he : Tendsto (fun s => ∑ i ∈ s, wt X i) atTop (𝓝 (1:ℝ)) := h.total
  exact he.comp kept_cofinal

theorem Normal.trace_target (h : Normal D) {b : Finset B} (hp : 0 < weight D b) :
    (target D b).trace = 1 := by
  have hz := (Complex.nonneg_iff.mp (h.psd.submatrix (fun i : b => i.val)).trace_nonneg).2
  unfold target
  rw [trace_smul]
  apply Complex.ext
  · rw [Complex.smul_re, smul_eq_mul, rest_mass, inv_mul_cancel₀ hp.ne', Complex.one_re]
  · rw [Complex.smul_im, Complex.one_im]
    change 0 = (rest D b).trace.im at hz
    rw [← hz, smul_zero]

theorem Normal.grow (h : Normal D) {b : Finset B} (hp : 0 < weight D b) :
    (target D b - rest D b).PosSemidef := by
  have h1 : 1 ≤ (weight D b)⁻¹ := (one_le_inv₀ hp).mpr (h.le b)
  have h2 : (rest D b).PosSemidef := h.psd.submatrix _
  have hh := h2.smul (sub_nonneg.mpr h1)
  rwa [sub_smul, one_smul] at hh

theorem rank_target (h : RankTwo D) (b : Finset B) : (target D b).rank ≤ 2 := by
  classical
  have e : target D b = ((weight D b)⁻¹ • (1 : Matrix b b ℂ)) * rest D b := by
    rw [Matrix.smul_mul,one_mul]; rfl
  rw [e]
  exact (rank_mul_le_right _ _).trans (h b)

theorem Normal.difference (h : Normal X) (w : Window B S) :
    (rest (prior X) w.1 - marg (cut X w)).PosSemidef := by
  let A : S → Matrix w.1 w.1 ℂ := fun s => rest (block X s) w.1
  let D' : Matrix w.1 w.1 ℂ := Matrix.of fun i j => ∑' s, A s i j
  have hm : (D' - ∑ s ∈ w.2, A s).PosSemidef :=
    psd_tail (A := A) (D := D') (fun s => (h.psd.submatrix (fun b => Sum.inr (s,b))).submatrix _)
      (fun i j => (h.entry i.val j.val).hasSum) w.2
  have eq : rest (prior X) w.1 - marg (cut X w) = D' - ∑ s ∈ w.2, A s := by
    ext i j : 1
    simp only [Matrix.sub_apply,Matrix.sum_apply,D',Matrix.of_apply]
    change (X (.inl i.val) (.inl j.val) + ∑' s, A s i j) -
      (X (.inl i.val) (.inl j.val) + ∑ s : w.2, A s.val i j) = _
    rw [add_sub_add_left_eq_sub, Finset.sum_coe_sort w.2 (fun s => A s i j)]
  rw [eq]
  exact hm

theorem Normal.dominates (h : Normal X) (w : Window B S)
    (hp : 0 < weight (prior X) w.1) :
    (target (prior X) w.1 - marg (cut X w)).PosSemidef := by
  have hh := (h.receiver.grow hp).add (h.difference w)
  rwa [sub_add_sub_cancel] at hh

theorem Normal.cut_cost (h : Normal X) (w : Window B S) :
    cost (cut X w) (fun _ => 1) ≤ ∑' p, used X p := by
  let f : (w.2 × w.1) ↪ S × B := (Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _)
  have hh := h.exc.sum_le_tsum (Finset.univ.map f) (fun _ _ => h.nn _)
  rw [Finset.sum_map] at hh
  simp only [cost,one_mul]
  exact hh

end Light.Inf
end
end IllCut

/-! ## 48. IllMany -/
section IllMany
/-! Finite families of measurement effects and the readout model. -/
namespace Light
noncomputable section
namespace Density
open Game Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {B S O E I J Y : Type} [Fintype B] [Fintype S] [Fintype O]
  [Fintype I] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def splitRows (A : J → Matrix I I ℂ) (x : I → E) (i : J × I) : E :=
  changeBasis (A i.1) x i.2

variable [DecidableEq I]

theorem split_same {A : J → Matrix I I ℂ} (h : ∑ j, A j * star (A j) = 1) (x y : I → E) :
    Same x y (splitRows A x) (splitRows A y) := by
  intro L
  have eq : corr (splitRows A x) (splitRows A y) L =
      ∑ j, corr (changeBasis (A j) x) (changeBasis (A j) y) L := by
    rw [corr, Fintype.sum_prod_type]
    rfl
  rw [eq]
  simp_rw [measured]
  rw [← Matrix.trace_sum,← Finset.mul_sum,h,mul_one]
  rfl

variable [DecidableEq B] [DecidableEq S] {M N : State B S} {T : Y → J → State B S} {e : ℝ}

/-- Realize all finite POVMs simultaneously from a common pair of admissible states. -/
theorem many_possible (hm : M.PosSemidef) (hn : N.PosSemidef)
    (hm1 : M.trace = 1) (hn1 : N.trace = 1) (hc : marg M = marg N)
    (hmE : cost M (fun _ => 1) ≤ e) (hnE : cost N (fun _ => 1) ≤ e)
    (ht : ∀ y j, (T y j).PosSemidef) (ht1 : ∀ y, ∑ j, T y j = 1) :
    Possible e (fun y j => (M * T y j).trace.re) (fun y j => (N * T y j).trace.re) := by
  obtain ⟨x,a,rfl⟩ := prepare M hm
  obtain ⟨z,b,rfl⟩ := prepare N hn
  refine ⟨B,S,EuclideanSpace ℂ (Space B S),inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,x,z,a,b,?_,?_,?_,?_,?_,?_⟩
  · rw [← mass_join,← tr]
    change (joint x a).trace.re = _
    rw [hm1,Complex.one_re]
  · rw [← mass_join,← tr]
    change (joint z b).trace.re = _
    rw [hn1,Complex.one_re]
  · rwa [cost_joint,unit_energy] at hmE
  · rwa [cost_joint,unit_energy] at hnE
  · rw [marg_joint,marg_joint] at hc
    intro i j
    exact (marginalMat_apply x a i j).symm.trans
      ((congrArg (fun D => D i j) hc).trans (marginalMat_apply z b i j))
  · intro y
    choose A _ hA using fun j => factor (T y j) (ht y j)
    have h : ∑ j, A j * star (A j) = 1 := by simp_rw [hA]; exact ht1 y
    refine ⟨Space B S, inferInstance, splitRows A (joinR x a), splitRows A (joinR z b),
      ⟨split_same h _ _,split_same h _ _,split_same h _ _,split_same h _ _⟩,?_,?_⟩
    · intro j
      dsimp only
      rw [← hA j, joint,← born]
      rfl
    · intro j
      dsimp only
      rw [← hA j, joint,← born]
      rfl


omit [DecidableEq I] in
theorem mix_columns (V : EuclideanSpace ℂ I →ₗᵢ[ℂ] EuclideanSpace ℂ ((J × O) ⊕ I))
    {x : I → E} {u : J × O → E}
    (h : ∀ p, V (column x p) = packed (column u p) (0 : EuclideanSpace ℂ I)) :
    (∀ j, mix (Matrix.of fun i o => rows V i (.inl (j,o))) x = fun o => u (j,o)) ∧
    mix (Matrix.of fun i k => rows V i (.inr k)) x = 0 := by
  constructor
  · intro j
    funext o
    apply ext_inner_left ℂ
    intro v
    let p : StrongDual ℂ E := InnerProductSpace.toDualMap ℂ E v
    have a := entry V (column x p) (Sum.inl (j,o))
    rw [h] at a
    rw [mix,inner_sum]
    simp_rw [inner_smul_right]
    exact a.symm
  · funext k
    apply ext_inner_left ℂ
    intro v
    let p : StrongDual ℂ E := InnerProductSpace.toDualMap ℂ E v
    have a := entry V (column x p) (Sum.inr k)
    rw [h] at a
    rw [mix,inner_sum,Pi.zero_apply,inner_zero_right]
    simp_rw [inner_smul_right]
    exact a.symm

variable [FiniteDimensional ℂ E]

/-- Complete the effects to a POVM by assigning the unused subspace to one label.
This extra effect has zero probability on each input. -/
theorem effects {x z : I → E} {u v : J × O → E}
    (h : Readout x z u v) (j₀ : J) :
    ∃ T : J → Matrix I I ℂ, (∀ j, (T j).PosSemidef) ∧ (∑ j, T j) = 1 ∧
      (∀ j, (rho x * T j).trace.re = ∑ o, ‖u (j,o)‖^2) ∧
      (∀ j, (rho z * T j).trace.re = ∑ o, ‖v (j,o)‖^2) := by
  classical
  obtain ⟨V,hV⟩ := h.full_isometry
  let A : J → Matrix I O ℂ := fun j => Matrix.of fun i o => rows V i (.inl (j,o))
  let D : Matrix I I ℂ := Matrix.of fun i k => rows V i (.inr k)
  let T : J → Matrix I I ℂ := fun j => A j * (A j)ᴴ + if j = j₀ then D * Dᴴ else 0
  have eq : ∑ j, A j * (A j)ᴴ + D * Dᴴ = 1 := by
    ext i k
    let b := EuclideanSpace.basisFun I ℂ
    have t := V.inner_map_map (b k) (b i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_prod_type, b.inner_eq_ite] at t
    simp only [eq_comm (a:=k)] at t
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,conjTranspose_apply,Matrix.one_apply]
    exact t
  have hz {K : Type} [Fintype K] (a : K → E) : column a 0 = 0 := by ext; simp [column]
  have prob {a : I → E} {b : J × O → E}
      (hv : ∀ p, V (column a p) = packed (column b p) (0 : EuclideanSpace ℂ I)) :
      ∀ j, (rho a * T j).trace.re = ∑ o, ‖b (j,o)‖^2 := by
    obtain ⟨ha,hd⟩ := mix_columns V hv
    change ∀ j, mix (A j) a = fun o => b (j,o) at ha
    change mix D a = 0 at hd
    intro j
    have w : (rho a * (D * Dᴴ)).trace.re = 0 := by rw [tr_mix, hd]; simp [mass]
    dsimp only [T]
    rw [mul_add,Matrix.trace_add,Complex.add_re,tr_mix,ha]
    split
    · rw [w,add_zero]
      rfl
    · simp [mass]
  refine ⟨T,?_,?_,prob ?_,prob ?_⟩
  · intro j
    apply (posSemidef_self_mul_conjTranspose (A j)).add
    split
    · exact posSemidef_self_mul_conjTranspose _
    · exact Matrix.PosSemidef.zero
  · simpa only [T,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using eq
  · intro p
    simpa only [columns,LinearMap.coe_mk,AddHom.coe_mk,hz,add_zero] using hV (p,0)
  · intro p
    simpa only [columns,LinearMap.coe_mk,AddHom.coe_mk,hz,zero_add] using hV (0,p)


/-- Convert a common preparation with all its settings to ordinary density matrices and POVMs. -/
theorem many_matrices {P Q : Y → J → ℝ} (h : Realize B S E e P Q) :
    ∃ (M N : State B S) (T : Y → J → State B S),
      M.PosSemidef ∧ N.PosSemidef ∧ M.trace = 1 ∧ N.trace = 1 ∧ marg M = marg N ∧
      cost M (fun _ => 1) ≤ e ∧ cost N (fun _ => 1) ≤ e ∧
      (∀ y j, (T y j).PosSemidef) ∧ (∀ y, ∑ j, T y j = 1) ∧
      (∀ y j, P y j = (M * T y j).trace.re) ∧ (∀ y j, Q y j = (N * T y j).trace.re) := by
  obtain ⟨x,z,a,b,hx,hz,ha,hb,hc,m⟩ := h
  have each (y : Y) : ∃ T : J → State B S,
      (∀ j, (T j).PosSemidef) ∧ (∑ j, T j) = 1 ∧
      (∀ j, P y j = (joint x a * T j).trace.re) ∧ (∀ j, Q y j = (joint z b * T j).trace.re) := by
    obtain ⟨O,_,U,V,hout,hp,hq⟩ := m y
    have nj : Nonempty J := by
      by_contra! empty
      have hh := hout.xx.mass_eq
      rw [mass_join,hx] at hh
      simp [mass] at hh
    obtain ⟨j₀⟩ := nj
    obtain ⟨R,hr,hr1,hu,hv⟩ := effects hout j₀
    exact ⟨R,hr,hr1,fun j => (hp j).trans (hu j).symm,fun j => (hq j).trans (hv j).symm⟩
  choose T ht ht1 hp hq using each
  refine ⟨joint x a,joint z b,T,rho_psd _,rho_psd _,?_,?_,?_,?_,?_,ht,ht1,hp,hq⟩
  · rw [joint,rho_trace,mass_join,hx,Complex.ofReal_one]
  · rw [joint,rho_trace,mass_join,hz,Complex.ofReal_one]
  · rw [marg_joint,marg_joint]
    ext i j
    rw [marginalMat_apply,marginalMat_apply,hc]
  · rwa [cost_joint,unit_energy]
  · rwa [cost_joint,unit_energy]

end Density
end
end Light
end IllMany

/-! ## 49. IllMix -/
section IllMix
/-! Rectangular Born sums on finite blocks. The Schur product of a state
with the transpose of an effect is a Gram matrix. Its quadratic form on
an indicator is bounded by the corresponding diagonal mass of the state. -/
namespace Light.Inf
open scoped InnerProductSpace ComplexOrder
noncomputable section
variable {I : Type}

def mixed (M T : Matrix I I ℂ) (a b : Finset I) : ℝ :=
  (∑ i ∈ a, ∑ j ∈ b, M i j * T j i).re

variable [Fintype I] [DecidableEq I] {M T : Matrix I I ℂ}

theorem mixed_gram (hm : M.PosSemidef) (ht : T.PosSemidef) :
    ∃ z : I → EuclideanSpace ℂ (I × I),
      ∀ i j, ⟪z i, z j⟫_ℂ = M i j * T j i := by
  obtain ⟨Q,hq,_⟩ := Density.factor M hm
  obtain ⟨R,_,hr⟩ := Density.factor T ht
  refine ⟨fun i => WithLp.toLp 2 (fun p : I × I => Q p.1 i * R i p.2), ?_⟩
  intro i j
  rw [← hq, ← hr]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Pi.star_apply, Fintype.sum_prod_type, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, star_mul, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

omit [DecidableEq I] in
theorem mixed_inner {z : I → EuclideanSpace ℂ (I × I)}
    (hz : ∀ i j, ⟪z i, z j⟫_ℂ = M i j * T j i) (a b : Finset I) :
    (∑ i ∈ a, ∑ j ∈ b, M i j * T j i) = ⟪∑ i ∈ a, z i, ∑ j ∈ b, z j⟫_ℂ := by
  rw [sum_inner]
  simp only [inner_sum, hz]

theorem mixed_nonneg (hm : M.PosSemidef) (ht : T.PosSemidef) (a : Finset I) :
    0 ≤ mixed M T a a := by
  obtain ⟨z,hz⟩ := mixed_gram hm ht
  rw [mixed,mixed_inner hz]
  exact (sq_nonneg _).trans_eq (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

theorem mixed_diag_le (hm : M.PosSemidef) (hc : (1 - T).PosSemidef) (a : Finset I) :
    mixed M T a a ≤ ∑ i ∈ a, (M i i).re := by
  have eq : mixed M T a a + mixed M (1-T) a a = ∑ i ∈ a, (M i i).re := by
    rw [mixed,mixed,← Complex.add_re,← Complex.re_sum]
    apply congrArg Complex.re
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add, Matrix.sub_apply, add_sub_cancel, Matrix.one_apply, mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq',ite_eq_left hi]
  exact (le_add_of_nonneg_right (mixed_nonneg hm hc a)).trans_eq eq

theorem mixed_norm_le (hm : M.PosSemidef) (ht : T.PosSemidef) (hc : (1-T).PosSemidef)
    (a b : Finset I) :
    ‖∑ i ∈ a, ∑ j ∈ b, M i j * T j i‖ ≤
      Real.sqrt (∑ i ∈ a, (M i i).re) * Real.sqrt (∑ i ∈ b, (M i i).re) := by
  obtain ⟨z,hz⟩ := mixed_gram hm ht
  have h (s : Finset I) : ‖∑ i ∈ s, z i‖ ≤ Real.sqrt (∑ i ∈ s, (M i i).re) := by
    have h0 := mixed_diag_le hm hc s
    rw [mixed,mixed_inner hz] at h0
    have h1 := (inner_self_eq_norm_sq (𝕜 := ℂ) (∑ i ∈ s, z i)).symm.le.trans h0
    exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt h1)
  rw [mixed_inner hz]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (h a) (h b) (norm_nonneg _) (Real.sqrt_nonneg _))

theorem mixed_le (hm : M.PosSemidef) (ht : T.PosSemidef) (hc : (1-T).PosSemidef)
    (a b : Finset I) :
    |mixed M T a b| ≤ Real.sqrt (∑ i ∈ a, (M i i).re) * Real.sqrt (∑ i ∈ b, (M i i).re) :=
  (Complex.abs_re_le_norm _).trans (mixed_norm_le hm ht hc a b)

theorem trace_bound (hm : M.PosSemidef) (ht : T.PosSemidef) (hc : (1-T).PosSemidef) :
    0 ≤ (M*T).trace.re ∧ (M*T).trace.re ≤ M.trace.re := by
  simpa only [mixed,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum] using
    And.intro (mixed_nonneg hm ht Finset.univ) (mixed_diag_le hm hc Finset.univ)
end
end Light.Inf
end IllMix

/-! ## 50. IllRepair -/
section IllRepair
/-! Return missing receiver mass to the vacuum block. The positive correction
fixes the receiver marginal without changing the cost of any retained excitation. -/
namespace Light.Inf
open Matrix Light.Density
open scoped ComplexOrder
noncomputable section

variable {B S : Type} [Fintype B] [Fintype S]
variable {M : State B S} {D : Matrix B B ℂ}

def repair (M : State B S) (D : Matrix B B ℂ) : State B S :=
  M + Matrix.fromBlocks (D - marg M) 0 0 0

theorem vacuum_psd (hd : (D - marg M).PosSemidef) :
    (Matrix.fromBlocks (D - marg M) 0 0 0 : State B S).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · unfold Matrix.IsHermitian
    rw [fromBlocks_conjTranspose,hd.isHermitian.eq,conjTranspose_zero,conjTranspose_zero,
      conjTranspose_zero]
  · intro x
    rw [fromBlocks_mulVec]
    simpa only [dotProduct,Fintype.sum_sum_type,Pi.star_apply,zero_mulVec,add_zero,
      Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,Function.comp_apply]
      using hd.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

theorem repair_psd (hm : M.PosSemidef) (hd : (D - marg M).PosSemidef) :
    (repair M D).PosSemidef :=
  hm.add (vacuum_psd hd)

omit [Fintype B] in
theorem repair_marg (M : State B S) (D : Matrix B B ℂ) : marg (repair M D) = D := by
  ext i j
  simp only [repair,marg,Matrix.of_apply,Matrix.add_apply,fromBlocks_apply₁₁,fromBlocks_apply₂₂,
    Matrix.zero_apply,add_zero,Matrix.sub_apply]
  ring

theorem repair_cost (M : State B S) (D : Matrix B B ℂ) (w : S → ℝ) :
    cost (repair M D) w = cost M w := by
  simp only [cost,repair,Matrix.add_apply,fromBlocks_apply₂₂,Matrix.zero_apply,add_zero]

theorem marg_trace (M : State B S) : (marg M).trace = M.trace := by
  simp only [marg,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,Finset.sum_add_distrib,
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_comm

theorem repair_trace (M : State B S) (D : Matrix B B ℂ) : (repair M D).trace = D.trace := by
  rw [← marg_trace (repair M D),repair_marg]

theorem repair_error [DecidableEq B] [DecidableEq S] {T : State B S}
    (hd : (D - marg M).PosSemidef) (h1 : D.trace = 1) (ht : T.PosSemidef)
    (hc : (1-T).PosSemidef) :
    |((repair M D) * T).trace.re - (M*T).trace.re| ≤ 1 - M.trace.re := by
  obtain ⟨lo,hi⟩ := trace_bound (vacuum_psd hd) ht hc
  rw [repair,add_mul,Matrix.trace_add,Complex.add_re,add_sub_cancel_left,abs_of_nonneg lo]
  rw [trace_fromBlocks,Matrix.trace_zero,add_zero,Matrix.trace_sub,marg_trace,h1,Complex.sub_re,
    Complex.one_re] at hi
  exact hi

end
end Light.Inf
end IllRepair

/-! ## 51. IllRect -/
section IllRect
/-! Arbitrary index sets. The finite rectangular estimate controls both
iterated sums and yields a uniform square truncation error. No interchange
of infinite summations or absolute convergence over pairs is assumed. -/
noncomputable section
namespace Light.Inf
open Filter Topology Matrix
open scoped ComplexOrder

variable {I : Type} [DecidableEq I] {M T : Matrix I I ℂ}

theorem rect_bound (h : Normal M) (ht : Effect T) (a b : Finset I) :
    ‖∑ i ∈ a, ∑ j ∈ b, M i j * T j i‖ ≤
      Real.sqrt (∑ i ∈ a, wt M i) * Real.sqrt (∑ i ∈ b, wt M i) := by
  let u := a ∪ b
  let val : u → I := Subtype.val
  have hC : (1 - T.submatrix val val).PosSemidef := by
    have h0 := ht.other.submatrix val
    rw [Matrix.submatrix_sub,Pi.sub_apply,Pi.sub_apply,Matrix.submatrix_one val Subtype.val_injective] at h0
    exact h0
  have ha : ∀ x ∈ a, x ∈ u := fun _ hx => Finset.mem_union_left _ hx
  have hb : ∀ x ∈ b, x ∈ u := fun _ hx => Finset.mem_union_right _ hx
  have h0 := mixed_norm_le (h.psd.submatrix val) (ht.pos.submatrix val) hC
    (a.subtype (· ∈ u)) (b.subtype (· ∈ u))
  have eq (i : I) : (∑ j ∈ b.subtype (· ∈ u), M i j.val * T j.val i) =
      ∑ j ∈ b, M i j * T j i :=
    Finset.sum_subtype_of_mem (fun j => M i j * T j i) hb
  simp only [submatrix_apply,val,eq] at h0
  rw [Finset.sum_subtype_of_mem (fun i => ∑ j ∈ b, M i j * T j i) ha,
    Finset.sum_subtype_of_mem (fun i => (M i i).re) ha, Finset.sum_subtype_of_mem (fun i => (M i i).re) hb] at h0
  exact h0

omit [DecidableEq I] in
theorem Normal.sqrt_le (h : Normal M) (a : Finset I) : Real.sqrt (∑ i ∈ a, wt M i) ≤ 1 :=
  (Real.sqrt_le_sqrt (h.le a)).trans_eq Real.sqrt_one

theorem rect_bound_left (h : Normal M) (ht : Effect T) (a b : Finset I) :
    ‖∑ i ∈ a, ∑ j ∈ b, M i j * T j i‖ ≤ Real.sqrt (∑ i ∈ a, wt M i) :=
  (rect_bound h ht a b).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (h.sqrt_le b))

theorem rect_bound_right (h : Normal M) (ht : Effect T) (a b : Finset I) :
    ‖∑ i ∈ a, ∑ j ∈ b, M i j * T j i‖ ≤ Real.sqrt (∑ i ∈ b, wt M i) :=
  (rect_bound h ht a b).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (h.sqrt_le a))

omit [DecidableEq I] in
theorem rect_summable (h : Normal M) {f : I → ℂ}
    (hf : ∀ a : Finset I, ‖∑ i ∈ a, f i‖ ≤ Real.sqrt (∑ i ∈ a, wt M i)) :
    Summable f := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h.total.summable (ε^2) (sq_pos_of_pos hε)
  refine ⟨s,fun t ht => (hf t).trans_lt ((Real.sqrt_lt' hε).mpr ?_)⟩
  exact (le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using hs t ht)

theorem rect_tail_bound (h : Normal M) {f : I → ℂ}
    (hf : ∀ a : Finset I, ‖∑ i ∈ a, f i‖ ≤ Real.sqrt (∑ i ∈ a, wt M i))
    (u : Finset I) :
    ‖(∑' i, f i) - ∑ i ∈ u, f i‖ ≤ Real.sqrt (1 - ∑ i ∈ u, wt M i) := by
  have ht : Tendsto (fun a : Finset I => ∑ i ∈ a, f i) atTop (𝓝 (∑' i, f i)) :=
    (rect_summable h hf).hasSum
  refine le_of_tendsto (ht.sub_const (∑ i ∈ u, f i)).norm ?_
  filter_upwards [eventually_ge_atTop u] with a ha
  rw [← Finset.sum_sdiff (f := f) ha, add_sub_cancel_right]
  apply (hf _).trans
  apply Real.sqrt_le_sqrt
  rw [le_sub_iff_add_le,Finset.sum_sdiff ha]
  exact h.le a

theorem row_sum (h : Normal M) (ht : Effect T) (i : I) :
    Summable (fun j => M i j * T j i) := by
  apply rect_summable h
  intro a
  simpa only [Finset.sum_singleton] using rect_bound_right h ht {i} a

theorem rect_inner_hasSum (h : Normal M) (ht : Effect T) (u : Finset I) :
    HasSum (fun j => ∑ i ∈ u, M i j * T j i) (∑ i ∈ u, ∑' j, M i j * T j i) :=
  hasSum_sum (f := fun i j => M i j * T j i) fun i _ => (row_sum h ht i).hasSum

theorem rect_outer_bound (h : Normal M) (ht : Effect T) (u : Finset I) :
    ‖∑ i ∈ u, ∑' j, M i j * T j i‖ ≤ Real.sqrt (∑ i ∈ u, wt M i) := by
  have hl : Tendsto (fun a : Finset I => ∑ j ∈ a, ∑ i ∈ u, M i j * T j i)
      atTop (𝓝 (∑ i ∈ u, ∑' j, M i j * T j i)) := rect_inner_hasSum h ht u
  refine le_of_tendsto' hl.norm (fun a => ?_)
  rw [Finset.sum_comm]
  exact rect_bound_left h ht u a

theorem trace_sum (h : Normal M) (ht : Effect T) :
    Summable (fun i => ∑' j, M i j * T j i) :=
  rect_summable h (rect_outer_bound h ht)

theorem square_error (h : Normal M) (ht : Effect T) (u : Finset I) :
    ‖expect M T - ∑ i ∈ u, ∑ j ∈ u, M i j * T j i‖ ≤
      2 * Real.sqrt (1 - ∑ i ∈ u, wt M i) := by
  have h1 := rect_tail_bound h (f := fun i => ∑' j, M i j * T j i)
    (rect_outer_bound h ht) u
  have h2 := rect_tail_bound h (f := fun j => ∑ i ∈ u, M i j * T j i)
    (fun a => by rw [Finset.sum_comm]; exact rect_bound_right h ht u a) u
  rw [(rect_inner_hasSum h ht u).tsum_eq, Finset.sum_comm (s := u) (t := u)] at h2
  rw [expect,← sub_add_sub_cancel _ (∑ i ∈ u, ∑' j, M i j * T j i), two_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end Light.Inf
end
end IllRect

/-! ## 52. IllApprox -/
section IllApprox
/-! Positive finite replacements with exactly one common prior.
The probability estimate depends on the discarded mass alone, uniformly in the effect. -/
noncomputable section
namespace Light.Inf
open Filter Topology Matrix Density
open scoped ComplexOrder
variable {I K B S J Y : Type}

def approxState (X : State B S) (w : Window B S) : State w.1 w.2 :=
  repair (cut X w) (target (prior X) w.1)

def loss (X : State B S) (w : Window B S) := 1 - (cut X w).trace.re
def err (d : ℝ) := 2 * Real.sqrt d + d
def observed (X T : State B S) (w : Window B S) :=
  (approxState X w * cut T w).trace.re

variable {X Z T : State B S} {w : Window B S} {e : ℝ}

theorem Normal.approx_psd (h : Normal X) (hp : 0 < weight (prior X) w.1) :
    (approxState X w).PosSemidef :=
  repair_psd (h.psd.submatrix _) (h.dominates w hp)

theorem Normal.approx_trace (h : Normal X) (hp : 0 < weight (prior X) w.1) :
    (approxState X w).trace = 1 :=
  (repair_trace _ _).trans (h.receiver.trace_target hp)

theorem Normal.approx_cap (h : Normal X) (w : Window B S) :
    cost (approxState X w) (fun _ => 1) ≤ ∑' p, used X p :=
  (repair_cost _ _ _).le.trans (h.cut_cost w)

theorem approx_rank (hr : RankTwo (prior X)) (w : Window B S) :
    (marg (approxState X w)).rank ≤ 2 := by
  rw [approxState,repair_marg]
  exact rank_target hr _

theorem Pair.approx_prior (h : Pair X Z e) (w : Window B S) :
    marg (approxState X w) = marg (approxState Z w) := by
  rw [approxState,approxState,repair_marg,repair_marg,h.same]

theorem Normal.loss_nonneg (h : Normal X) (w : Window B S) : 0 ≤ loss X w := by
  rw [loss,cut_mass]
  exact sub_nonneg.mpr (h.le _)

theorem Normal.loss_limit (h : Normal X) :
    Tendsto (loss X) atTop (𝓝 0) := by
  unfold loss
  simpa only [sub_self] using h.cut_limit.const_sub 1

theorem Normal.err_limit (h : Normal X) :
    Tendsto (fun w => err (loss X w)) atTop (𝓝 0) := by
  have hh := (Real.continuous_sqrt.tendsto 0).comp h.loss_limit
  simpa only [err, Function.comp_def,Real.sqrt_zero,mul_zero,add_zero] using
    (hh.const_mul 2).add h.loss_limit

variable [DecidableEq B] [DecidableEq S]

theorem Effect.complement (ht : Effect T) : Effect (1-T) :=
  ⟨ht.other, by rw [sub_sub_cancel]; exact ht.pos⟩

theorem Effect.restrict (ht : Effect T) (w : Window B S) : Effect (cut T w) := by
  refine ⟨ht.pos.submatrix _,?_⟩
  rw [← cut_compl]
  exact ht.other.submatrix _

theorem Normal.error (h : Normal X) (hp : 0 < weight (prior X) w.1) (ht : Effect T) :
    |observed X T w - chance X T| ≤ err (loss X w) := by
  have h1 := repair_error (h.dominates w hp) (h.receiver.trace_target hp)
    (ht.restrict w).pos (ht.restrict w).other
  have h2 : |(cut X w * cut T w).trace.re - chance X T| ≤ 2 * Real.sqrt (loss X w) := by
    rw [abs_sub_comm,chance,← Complex.sub_re,cut_expect,loss,cut_mass]
    exact (Complex.abs_re_le_norm _).trans (square_error h ht _)
  unfold err
  rw [add_comm]
  exact (abs_sub_le _ (cut X w * cut T w).trace.re _).trans (add_le_add h1 h2)

theorem Normal.converges (h : Normal X) (ht : Effect T) :
    Tendsto (observed X T) atTop (𝓝 (chance X T)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h.err_limit
  filter_upwards [h.receiver.positive_windows (S := S)] with w hp
  rw [Real.norm_eq_abs]
  exact h.error hp ht

theorem Normal.uniform_effects (h : Normal X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in atTop, ∀ T : State B S, Effect T → |observed X T w - chance X T| < ε := by
  filter_upwards [h.receiver.positive_windows (S := S), h.err_limit.eventually
    (gt_mem_nhds he)] with w hp hu
  exact fun _ ht => (h.error hp ht).trans_lt hu

theorem Pair.admissible (h : Pair X Z e) (ht : Effect T)
    (hp : 0 < weight (prior X) w.1) :
    Admissible (approxState X w) (approxState Z w) (cut T w) e (fun _ => 1) := by
  have hz : 0 < weight (prior Z) w.1 := h.same ▸ hp
  exact ⟨h.first.approx_psd hp, h.second.approx_psd hz, h.first.approx_trace hp,
    h.second.approx_trace hz,(ht.restrict w).pos,(ht.restrict w).other,
    h.approx_prior w, fun _ => le_rfl,(h.first.approx_cap w).trans h.capM,
    (h.second.approx_cap w).trans h.capN⟩

theorem Pair.score_limit (h : Pair X Z e) (ht : Effect T) :
    Tendsto (fun w => probability (approxState X w) (approxState Z w) (cut T w))
      atTop (𝓝 (score X Z T)) := by
  have hl := ((h.first.converges ht).add (h.second.converges ht.complement)).div_const 2
  simpa only [score,probability,observed,cut_compl] using hl

end Light.Inf
end
end IllApprox

/-! ## 53. IllSharp -/
section IllSharp
/-! The optimal values, including attainment, are unchanged on passing from
finite matrices to normal states on arbitrary index sets. -/
noncomputable section
namespace Light.Inf
open Filter Topology Matrix Density
open scoped ComplexOrder
variable {I K B S J Y : Type}

variable {e u v r : ℝ}

def Wide3 (e v : ℝ) : Prop :=
  (∃ M N T : State (Fin 3) Unit, Admissible M N T e (fun _ => 1) ∧ probability M N T = v) ∧
  ∀ {B S : Type} [DecidableEq B] [DecidableEq S] (X Z T : State B S),
    Pair X Z e → Effect T → score X Z T ≤ v

def Wide2 (e v : ℝ) : Prop :=
  (∃ M N T : State (Fin 2) Unit, Admissible M N T e (fun _ => 1) ∧ probability M N T = v) ∧
  ∀ {B S : Type} [DecidableEq B] [DecidableEq S] (X Z T : State B S),
    Pair X Z e → Effect T → RankTwo (prior X) → score X Z T ≤ v

theorem lift_three (opt : Sharp3 e v) : Wide3 e v := by
  refine ⟨opt.1,?_⟩
  intro B S _ _ X Z T h ht
  apply le_of_tendsto (h.score_limit ht)
  filter_upwards [h.first.receiver.positive_windows (S := S)] with w hp
  exact opt.2 _ _ _ _ (h.admissible ht hp)

theorem lift_two (opt : Sharp2 e u) : Wide2 e u := by
  refine ⟨opt.1,?_⟩
  intro B S _ _ X Z T h ht hr
  apply le_of_tendsto (h.score_limit ht)
  filter_upwards [h.first.receiver.positive_windows (S := S)] with w hp
  exact opt.2 _ _ _ _ (h.admissible ht hp) (approx_rank hr w)

section
variable [Fintype B] [Fintype S] {X Z T : State B S}

theorem normal_finite {A : Matrix I I ℂ} [Fintype I] (ha : A.PosSemidef)
    (hu : A.trace = 1) : Normal A := by
  refine ⟨ha,?_⟩
  have hs : ∑ i, wt A i = 1 := by
    simpa only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,Complex.one_re,wt] using
      congrArg Complex.re hu
  rw [← hs]
  exact hasSum_fintype _

omit [Fintype B] in
theorem prior_finite (X : State B S) : prior X = marg X := by
  ext i j : 1
  simp only [prior,Matrix.of_apply,tsum_fintype,marg]
  rfl

theorem finite_pair (hx : X.PosSemidef) (hz : Z.PosSemidef) (tx : X.trace = 1)
    (tz : Z.trace = 1) (eq : marg X = marg Z) (cx : cost X (fun _ => 1) ≤ e)
    (cz : cost Z (fun _ => 1) ≤ e) : Pair X Z e := by
  refine ⟨normal_finite hx tx,normal_finite hz tz,by rw [prior_finite,prior_finite,eq],?_,?_⟩
  · simpa only [tsum_fintype,cost,one_mul,used,wt] using cx
  · simpa only [tsum_fintype,cost,one_mul,used,wt] using cz

theorem chance_finite [Fintype I] (A U : Matrix I I ℂ) :
    chance A U = (A * U).trace.re := by
  simp only [chance,expect,tsum_fintype,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]

theorem of_admissible [DecidableEq B] [DecidableEq S] {c : S → ℝ}
    (a : Admissible X Z T e c) : Pair X Z e := by
  refine from_energy (normal_finite a.first a.first_tr) (normal_finite a.second a.second_tr)
    (by rw [prior_finite,prior_finite,a.prior]) a.gap ?_ ?_
  · exact ⟨_,hasSum_fintype _,a.capM⟩
  · exact ⟨_,hasSum_fintype _,a.capN⟩

omit [Fintype S] in
theorem finite_rank {D : Matrix B B ℂ} (hr : D.rank ≤ 2) : RankTwo D :=
  fun _ => (rank_submatrix_le D _ _).trans hr

end

theorem sharp_three_iff : Wide3 e v ↔ Sharp3 e v := by
  refine ⟨fun h => ⟨h.1,?_⟩,lift_three⟩
  intro B S _ _ _ _ X Z T c a
  simpa only [score,probability,chance_finite] using
    h.2 X Z T (of_admissible a) ⟨a.effect,a.complement⟩

theorem sharp_two_iff : Wide2 e v ↔ Sharp2 e v := by
  refine ⟨fun h => ⟨h.1,?_⟩,lift_two⟩
  intro B S _ _ _ _ X Z T c a hr
  simpa only [score,probability,chance_finite] using
    h.2 X Z T (of_admissible a) ⟨a.effect,a.complement⟩ (by rw [prior_finite]; exact finite_rank hr)

/-- One qubit strategy with three prior levels dominates every normal competitor. -/
theorem three_levels (he : 0 ≤ e) : ∃ v, Wide3 e v := by
  obtain ⟨M,N,T,a,h⟩ := three_density he
  exact ⟨probability M N T,lift_three ⟨⟨M,N,T,a,rfl⟩,h⟩⟩

/-- The sharp bound when the receiver prior is supported on at most two levels. -/
theorem two_levels (he : 0 ≤ e) : ∃ u, Wide2 e u := by
  obtain ⟨M,N,T,a,h⟩ := two_density he
  exact ⟨probability M N T,lift_two ⟨⟨M,N,T,a,rfl⟩,h⟩⟩

theorem formula_three (he : 0 ≤ e) (hl : e ≤ threeLimit) (hr : atBest threeAt e r) :
    Wide3 e ((1+threeAt e r)/2) := lift_three (three_formula he hl hr)

theorem formula_two (he : 0 ≤ e) (hl : e ≤ twoLimit) (hr : atBest twoAt e r) :
    Wide2 e ((1+twoAt e r)/2) := lift_two (two_formula he hl hr)

theorem threshold_three (he : 0 ≤ e) : Wide3 e 1 ↔ threeLimit ≤ e :=
  sharp_three_iff.trans (three_threshold he)

theorem threshold_two (he : 0 ≤ e) : Wide2 e 1 ↔ twoLimit ≤ e :=
  sharp_two_iff.trans (two_threshold he)

theorem strict_gap (he : 0 < e) (hl : e < twoLimit) :
    ∃ u v, Wide2 e u ∧ Wide3 e v ∧ u < v := by
  obtain ⟨a,b,ha,hb,lt⟩ := Density.separation he hl
  exact ⟨a,b,lift_two ha,lift_three hb,lt⟩

theorem quarter_values :
    Wide3 (1/4) (19/20) ∧ ∃ u, Wide2 (1/4) u ∧
    0.938085322226523572437192 < u ∧ u < 0.9380853222265235724371925 := by
  obtain ⟨g,u,h,lo,hi⟩ := Density.at_quarter
  exact ⟨lift_three g,u,lift_two h,lo,hi⟩

end Light.Inf
end
end IllSharp

/-! ## 54. IllLaws -/
section IllLaws
/-! Arbitrary families of finite classical readouts. The net and its two
preparations are independent of both the measurement setting and the outcome. -/
noncomputable section
namespace Light.Inf
open Filter Topology Matrix Density
open scoped ComplexOrder
variable {I K B S J Y : Type}

variable [Fintype J] {e : ℝ} {P Q : Y → J → ℝ}

def Laws (e : ℝ) (P Q : Y → J → ℝ) : Prop :=
  ∃ (B S : Type) (_b : DecidableEq B) (_s : DecidableEq S)
    (X Z : State B S) (T : Y → J → State B S),
    Pair X Z e ∧ (∀ y j, (T y j).PosSemidef) ∧ (∀ y, ∑ j, T y j = 1) ∧
    (∀ y j, P y j = chance X (T y j)) ∧
    (∀ y j, Q y j = chance Z (T y j))

theorem povm_effect [DecidableEq I] {U : J → Matrix I I ℂ}
    (hp : ∀ j, (U j).PosSemidef) (hs : ∑ j, U j = 1) (j : J) :
    Effect (U j) := by
  classical
  refine ⟨hp j,?_⟩
  rw [← hs, ← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
  exact Matrix.posSemidef_sum _ fun i _ => hp i

theorem cut_povm [DecidableEq B] [DecidableEq S] {U : J → State B S}
    (hs : ∑ j, U j = 1) (w : Window B S) : ∑ j, cut (U j) w = 1 := by
  have eq : ∑ j, cut (U j) w = cut (∑ j, U j) w := by
    ext i k : 1
    simp only [Matrix.sum_apply,cut,Matrix.submatrix_apply]
  rw [eq,hs,cut]
  exact Matrix.submatrix_one _ (inc w).injective

theorem Pair.readouts [DecidableEq B] [DecidableEq S] {X Z : State B S}
    (h : Pair X Z e) {T : Y → J → State B S}
    (ht : ∀ y j, (T y j).PosSemidef) (hs : ∀ y, ∑ j, T y j = 1) :
    Realize (Fin 3) Unit (EuclideanSpace ℂ (Fin 2)) e
      (fun y j => chance X (T y j)) (fun y j => chance Z (T y j)) := by
  refine pointwise_limit_small (F := (atTop : Filter (Window B S)))
    (P := fun w y j => observed X (T y j) w) (Q := fun w y j => observed Z (T y j) w)
    h.nonneg ?_ (fun y j => h.first.converges (povm_effect (ht y) (hs y) j))
      (fun y j => h.second.converges (povm_effect (ht y) (hs y) j))
  filter_upwards [h.first.receiver.positive_windows (S := S)] with w hp
  have hz : 0 < weight (prior Z) w.1 := h.same ▸ hp
  exact many_possible (T := fun y j => cut (T y j) w)
    (h.first.approx_psd hp) (h.second.approx_psd hz)
    (h.first.approx_trace hp) (h.second.approx_trace hz) (h.approx_prior w)
    ((h.first.approx_cap w).trans h.capM) ((h.second.approx_cap w).trans h.capN)
    (fun y j => (ht y j).submatrix _) (fun y => cut_povm (hs y) w)

theorem laws_iff_small : Laws e P Q ↔
    Realize (Fin 3) Unit (EuclideanSpace ℂ (Fin 2)) e P Q := by
  constructor
  · rintro ⟨B,S,b,s,X,Z,T,h,ht,hs,hp,hq⟩
    rw [show P = _ from funext fun y => funext (hp y),
        show Q = _ from funext fun y => funext (hq y)]
    exact h.readouts ht hs
  · intro h
    obtain ⟨M,N,T,hm,hn,tm,tn,eq,cm,cn,ht,hs,hp,hq⟩ := many_matrices h
    exact ⟨Fin 3,Unit,inferInstance,inferInstance,M,N,T,finite_pair hm hn tm tn eq cm cn,ht,hs,
      fun y j => (hp y j).trans (chance_finite _ _).symm,
      fun y j => (hq y j).trans (chance_finite _ _).symm⟩

theorem laws_iff_finite (he : 0 ≤ e) : Laws e P Q ↔ Possible e P Q :=
  laws_iff_small.trans (all_outcomes he).symm

theorem laws_criterion (he : 0 ≤ e) (hl : e ≤ threeLimit) :
    Laws e P Q ↔ ∃ r, 0 ≤ r ∧ r ≤ e ∧ ∀ y, Criterion e r (P y) (Q y) :=
  (laws_iff_finite he).trans (probability_criterion he hl)

theorem laws_above (hl : threeLimit ≤ e) :
    Laws e P Q ↔ ∀ y, (∀ j, 0 ≤ P y j) ∧ (∀ j, 0 ≤ Q y j) ∧
      (∑ j, P y j) = 1 ∧ (∑ j, Q y j) = 1 :=
  (laws_iff_finite (threeLimit_bounds.1.le.trans hl)).trans (probability_above hl)

theorem conflict (h : Laws (1/4) P Q) (x y : Y) (g w : J → ℝ)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1) (hw : NoErrors (P y) (Q y) w)
    (hx : 19/20 ≤ guessRate (P x) (Q x) g) : answerRate (P y) (Q y) w ≤ 3/5 :=
  ((laws_iff_finite (by norm_num)).mp h).conflict_bound x y g w hg hw hx

end Light.Inf
end
end IllLaws

/-! ## 55. IllOper -/
section IllOper
/-! Direct formulation for bounded operators. The chosen joint basis is labelled
by a vacuum or an excited signal level, together with a receiver coordinate. -/
noncomputable section
namespace Light.Inf
open Filter Topology Matrix Density
open scoped ComplexOrder
variable {I K B S J Y : Type}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def OpState (b : ONBasis I H) (A : H →L[ℂ] H) : Prop :=
  OpPositive A ∧ HasSum (fun i => (inner ℂ (b.vec i) (A (b.vec i))).re) 1

def OpEffect (T : H →L[ℂ] H) := OpPositive T ∧ OpPositive (1-T)
def pairing (b : ONBasis I H) (A T : H →L[ℂ] H) :=
  ∑' i, inner ℂ (b.vec i) (A (T (b.vec i)))

def opScore (b : ONBasis I H) (A C T : H →L[ℂ] H) :=
  ((pairing b A T).re + (pairing b C (1-T)).re)/2

/-- The input-independent reduced operator is specified by its entries.
Only the diagonal energy expectation and the ordinary positivity and trace
conditions are assumed, never the existence of approximations. -/
structure Inputs (b : ONBasis (Space B S) H) (A C : H →L[ℂ] H) (e : ℝ) (w : S → ℝ) : Prop where
  left : OpState b A
  right : OpState b C
  shared : prior (coords b A) = prior (coords b C)
  gap : ∀ s, 1 ≤ w s
  capA : Energy (coords b A) w e
  capC : Energy (coords b C) w e

variable {b : ONBasis I H} {A C T : H →L[ℂ] H} {e : ℝ}

theorem OpState.normal (h : OpState b A) : Normal (coords b A) :=
  ⟨coords_psd b h.1,h.2⟩

theorem OpEffect.matrix [DecidableEq I] (b : ONBasis I H) (h : OpEffect T) :
    Effect (coords b T) := by
  have hc := coords_psd b h.2
  rw [coords_compl] at hc
  exact ⟨coords_psd b h.1,hc⟩

/-- If the operator range lies in a subspace of dimension at most two, every
finite principal block has rank at most two even in a non-adapted basis. -/
theorem rank_from_range (b : ONBasis I H) (D : H →L[ℂ] H)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V] (dim : Module.finrank ℂ V ≤ 2)
    (supp : ∀ x, D x ∈ V) : RankTwo (coords b D) := by
  intro s
  let F := Module.finBasis ℂ V
  let v : s → V := fun j => ⟨D (b.vec j.val), supp _⟩
  let U : Matrix s (Fin (Module.finrank ℂ V)) ℂ :=
    Matrix.of fun i k => inner ℂ (b.vec i.val) (V.subtype (F k))
  let R : Matrix (Fin (Module.finrank ℂ V)) s ℂ :=
    Matrix.of fun k j => F.repr (v j) k
  have eq : rest (coords b D) s = U * R := by
    ext i j : 1
    have hx := congrArg (fun z : V => inner ℂ (b.vec i.val) (V.subtype z)) (F.sum_repr (v j))
    simp only [map_sum,map_smul,inner_sum,inner_smul_right] at hx
    rw [Matrix.mul_apply]
    exact hx.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  change (rest (coords b D) s).rank ≤ 2
  rw [eq]
  exact (rank_mul_le_left U R).trans ((rank_le_card_width U).trans (by simpa using dim))

variable {u : ONBasis (Space B S) H} {w : S → ℝ}
theorem Inputs.valid (h : Inputs u A C e w) : Pair (coords u A) (coords u C) e :=
  from_energy h.left.normal h.right.normal h.shared h.gap h.capA h.capC

variable [CompleteSpace H]

theorem pairing_hasSum (h : OpState b A) (ht : OpEffect T) :
    HasSum (fun i => inner ℂ (b.vec i) (A (T (b.vec i)))) (pairing b A T) := by
  classical
  have he := (trace_sum h.normal (ht.matrix b)).hasSum
  rw [coords_trace] at he
  exact he.congr_fun (fun i => (coords_row b A T i).tsum_eq.symm)

theorem op_score_eq [DecidableEq I] (b : ONBasis I H) (A C T : H →L[ℂ] H) :
    opScore b A C T = score (coords b A) (coords b C) (coords b T) := by
  simp only [opScore,score,chance,expect,← coords_compl,coords_trace,pairing]

theorem Inputs.three (h : Inputs u A C e w) (ht : OpEffect T)
    {v : ℝ} (opt : Wide3 e v) : opScore u A C T ≤ v := by
  classical
  rw [op_score_eq]
  exact opt.2 _ _ _ h.valid (ht.matrix u)

theorem Inputs.two (h : Inputs u A C e w) (ht : OpEffect T)
    (dim : RankTwo (prior (coords u A))) {v : ℝ} (opt : Wide2 e v) :
    opScore u A C T ≤ v := by
  classical
  rw [op_score_eq]
  exact opt.2 _ _ _ h.valid (ht.matrix u) dim

theorem Inputs.two_support {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (h : Inputs u A C e w) (ht : OpEffect T)
    (bB : ONBasis B K) (D : K →L[ℂ] K) (eq : prior (coords u A) = coords bB D)
    (V : Submodule ℂ K) [FiniteDimensional ℂ V] (dim : Module.finrank ℂ V ≤ 2)
    (supp : ∀ x, D x ∈ V) {v : ℝ} (opt : Wide2 e v) : opScore u A C T ≤ v :=
  h.two ht (eq.symm ▸ rank_from_range bB D V dim supp) opt

theorem Inputs.outcomes [Fintype J] (h : Inputs u A C e w)
    (U : Y → J → H →L[ℂ] H) (hp : ∀ y j, OpPositive (U y j))
    (hs : ∀ y, ∑ j, U y j = 1) :
    Realize (Fin 3) Unit (EuclideanSpace ℂ (Fin 2)) e
      (fun y j => (pairing u A (U y j)).re) (fun y j => (pairing u C (U y j)).re) := by
  classical
  have eq : ∀ y, ∑ j, coords u (U y j) = 1 := by
    intro y
    rw [← coords_sum,hs,coords_one]
  simpa only [chance,expect,coords_trace,pairing] using
    h.valid.readouts (fun y j => coords_psd u (hp y j)) eq

end Light.Inf
end
end IllOper

/-! ## 56. IllPlace -/
section IllPlace
/-! Place the finite replacement back in the original Hilbert space, zero off
the retained block. The trace formula below holds for every bounded test. -/
noncomputable section
namespace Light.Inf
open Filter Topology Matrix Density
open scoped ComplexOrder
variable {I K B S J Y : Type}

open scoped ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype K] (b : ONBasis I H) (f : K ↪ I) (M : Matrix K K ℂ)

def place : H →L[ℂ] H :=
  ∑ i, ∑ j, (innerSL ℂ (b.vec (f j))).smulRight (M i j • b.vec (f i))

theorem place_apply (x : H) :
    place b f M x = ∑ i, ∑ j, inner ℂ (b.vec (f j)) x • M i j • b.vec (f i) := by
  change (ContinuousLinearMap.apply ℂ H x) (place b f M) = _
  simp only [place,map_sum]
  rfl

theorem place_finite :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ ∀ x, place b f M x ∈ V := by
  let s := Set.range (fun i => b.vec (f i))
  refine ⟨Submodule.span ℂ s,FiniteDimensional.span_of_finite ℂ (Set.finite_range _),?_⟩
  intro x
  rw [place_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (show b.vec (f i) ∈ s from ⟨i,rfl⟩)))

theorem place_positive (hm : M.PosSemidef) : OpPositive (place b f M) := by
  constructor
  · intro x y
    simp only [place_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have he : conj (M i j) = M j i := hm.isHermitian.apply j i
    rw [inner_conj_symm,he]
    ring
  · intro x
    apply le_of_le_of_eq (hm.dotProduct_mulVec_nonneg (fun i => inner ℂ (b.vec (f i)) x))
    simp only [place_apply,inner_sum,inner_smul_right,dotProduct,mulVec,Pi.star_apply,
      Complex.star_def,inner_conj_symm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem place_hasSum (T : H →L[ℂ] H) :
    HasSum (fun k => inner ℂ (b.vec k) (place b f M (T (b.vec k))))
      (M * (coords b T).submatrix f f).trace := by
  classical
  let F := fun (i j : K) (k : I) =>
    inner ℂ (b.vec (f j)) (T (b.vec k)) * (M i j * inner ℂ (b.vec k) (b.vec (f i)))
  have h (i j : K) : HasSum (F i j) (M i j * coords b T (f j) (f i)) := by
    have hh := hasSum_single (f := F i j) (f i) (by
      intro k hk
      simp only [F, (orthonormal_iff_ite.mp b.orth) k (f i), ite_eq_right hk,mul_zero])
    simpa only [F,(orthonormal_iff_ite.mp b.orth) (f i) (f i),ite_true,mul_one,coords,
      Matrix.of_apply,mul_comm] using hh
  simp only [place_apply,inner_sum,inner_smul_right,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    Matrix.submatrix_apply]
  exact hasSum_sum (f := fun i k => ∑ j, F i j k) fun i _ =>
    hasSum_sum (f := F i) fun j _ => h i j

theorem place_state (hm : M.PosSemidef) (hu : M.trace = 1) : OpState b (place b f M) := by
  classical
  refine ⟨place_positive b f M hm,?_⟩
  have ht := Complex.hasSum_re (place_hasSum b f M 1)
  rw [coords_one,submatrix_one _ f.injective,mul_one,hu,Complex.one_re] at ht
  exact ht

end Light.Inf
end
end IllPlace

/-! ## 57. IllContract -/
section IllContract
/-! Dual trace bounds for arbitrary bounded contractions. The rectangular
form is a sum of inner products of projected columns of a state factor. -/
namespace Light.Inf
noncomputable section
open scoped ComplexOrder ComplexConjugate
variable {I K : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def projectedCol (A : Matrix K K ℂ) (b : ONBasis I H) (f : K ↪ I)
    (a : Finset K) (k : K) := ∑ i ∈ a, A i k • b.vec (f i)

variable [Fintype K] [DecidableEq K] {M A : Matrix K K ℂ}

omit [DecidableEq K] in
theorem contract_expand (hf : A * star A = M) (b : ONBasis I H) (f : K ↪ I)
    (T : H →L[ℂ] H) (a c : Finset K) :
    (∑ i ∈ a, ∑ j ∈ c, M i j * coords b T (f j) (f i)) =
    ∑ k, inner ℂ (projectedCol A b f c k) (T (projectedCol A b f a k)) := by
  rw [← hf]
  simp only [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Complex.star_def,Finset.sum_mul,coords,Matrix.of_apply,projectedCol,map_sum,map_smul,
    sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem projected_mass (hf : A * star A = M) (b : ONBasis I H) (f : K ↪ I) (a : Finset K) :
    (∑ k, ‖projectedCol A b f a k‖ ^ 2) = ∑ i ∈ a, (M i i).re := by
  classical
  have hz := contract_expand hf b f 1 a a
  rw [coords_one] at hz
  have he : ∀ i ∈ a, (∑ j ∈ a, M i j * (1 : Matrix I I ℂ) (f j) (f i)) = M i i := by
    intro i hi
    simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', ite_eq_left hi]
  rw [Finset.sum_congr rfl he] at hz
  rw [← Complex.re_sum,hz,Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ =>
    (inner_self_eq_norm_sq (𝕜 := ℂ) (projectedCol A b f a k)).symm

theorem contract_rect (hm : M.PosSemidef) (b : ONBasis I H) (f : K ↪ I)
    {T : H →L[ℂ] H} (ht : ‖T‖ ≤ 1) (a c : Finset K) :
    ‖∑ i ∈ a, ∑ j ∈ c, M i j * coords b T (f j) (f i)‖ ≤
    Real.sqrt (∑ i ∈ a, (M i i).re) * Real.sqrt (∑ i ∈ c, (M i i).re) := by
  obtain ⟨A,_,hf⟩ := Density.factor M hm
  rw [contract_expand hf b f T a c,← projected_mass hf b f a,← projected_mass hf b f c]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun k => ‖projectedCol A b f a k‖) (fun k => ‖projectedCol A b f c k‖)))
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_comm]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((T.le_of_opNorm_le ht _).trans_eq (one_mul _)) (norm_nonneg _))

theorem contract_trace (hm : M.PosSemidef) (b : ONBasis I H) (f : K ↪ I)
    {T : H →L[ℂ] H} (ht : ‖T‖ ≤ 1) :
    ‖(M * (coords b T).submatrix f f).trace‖ ≤ M.trace.re := by
  have h := contract_rect hm b f ht Finset.univ Finset.univ
  rw [← sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
    (Complex.nonneg_iff.mp (hm.diag_nonneg (i := i))).1)] at h
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.submatrix_apply,Complex.re_sum]
    using h

end
end Light.Inf
end IllContract

/-! ## 58. IllDual -/
section IllDual
/-! Trace norm via its dual definition. The test set is the full operator
unit ball, not only selfadjoint effects. Convergence of the product trace
is proved before any estimate involving its supremum. -/
noncomputable section
namespace Light.Inf
open Filter Topology Matrix Density
open scoped ComplexOrder
variable {I K B S J Y : Type}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {b : ONBasis I H} {A T : H →L[ℂ] H}

theorem OpState.rect (h : OpState b A) (ht : ‖T‖ ≤ 1) (u v : Finset I) :
    ‖∑ i ∈ u, ∑ j ∈ v, coords b A i j * coords b T j i‖ ≤
      Real.sqrt (∑ i ∈ u, wt (coords b A) i) * Real.sqrt (∑ j ∈ v, wt (coords b A) j) := by
  classical
  let s := u ∪ v
  let f : s ↪ I := Function.Embedding.subtype _
  have hu : ∀ i ∈ u, i ∈ s := fun _ hi => Finset.mem_union_left _ hi
  have hv : ∀ i ∈ v, i ∈ s := fun _ hi => Finset.mem_union_right _ hi
  have hh := contract_rect (h.normal.psd.submatrix f) b f ht
    (u.subtype (· ∈ s)) (v.subtype (· ∈ s))
  have eq (i : I) : (∑ j ∈ v.subtype (· ∈ s), coords b A i (f j) * coords b T (f j) i) =
      ∑ j ∈ v, coords b A i j * coords b T j i :=
    Finset.sum_subtype_of_mem (fun j => coords b A i j * coords b T j i) hv
  simp only [Matrix.submatrix_apply,eq] at hh
  change ‖∑ i ∈ u.subtype (· ∈ s), ∑ j ∈ v, coords b A i.val j * coords b T j i.val‖ ≤
    Real.sqrt (∑ i ∈ u.subtype (· ∈ s), wt (coords b A) i.val) *
    Real.sqrt (∑ j ∈ v.subtype (· ∈ s), wt (coords b A) j.val) at hh
  rw [Finset.sum_subtype_of_mem (fun i => ∑ j ∈ v, coords b A i j * coords b T j i) hu,
    Finset.sum_subtype_of_mem (wt (coords b A)) hu,
    Finset.sum_subtype_of_mem (wt (coords b A)) hv] at hh
  exact hh

variable [CompleteSpace H]

theorem op_row_sum (b : ONBasis I H) (A T : H →L[ℂ] H) (u : Finset I) :
    HasSum (fun j => ∑ i ∈ u, coords b A i j * coords b T j i)
      (∑ i ∈ u, inner ℂ (b.vec i) (A (T (b.vec i)))) :=
  hasSum_sum (f := fun i j => coords b A i j * coords b T j i)
    fun i _ => coords_row b A T i

theorem OpState.outer (h : OpState b A) (ht : ‖T‖ ≤ 1) (u : Finset I) :
    ‖∑ i ∈ u, inner ℂ (b.vec i) (A (T (b.vec i)))‖ ≤
      Real.sqrt (∑ i ∈ u, wt (coords b A) i) := by
  have hl : Tendsto (fun v : Finset I => ∑ j ∈ v, ∑ i ∈ u, coords b A i j * coords b T j i)
      atTop (𝓝 (∑ i ∈ u, inner ℂ (b.vec i) (A (T (b.vec i))))) := op_row_sum b A T u
  refine le_of_tendsto' hl.norm (fun v => ?_)
  rw [Finset.sum_comm]
  exact (h.rect ht u v).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (h.normal.sqrt_le v))

theorem OpState.trace_contract (h : OpState b A) (ht : ‖T‖ ≤ 1) :
    HasSum (fun i => inner ℂ (b.vec i) (A (T (b.vec i)))) (pairing b A T) :=
  (rect_summable h.normal (h.outer ht)).hasSum

theorem OpState.square (h : OpState b A) (ht : ‖T‖ ≤ 1) (u : Finset I) :
    ‖pairing b A T - ∑ i ∈ u, ∑ j ∈ u, coords b A i j * coords b T j i‖ ≤
      2 * Real.sqrt (1 - ∑ i ∈ u, wt (coords b A) i) := by
  classical
  have hl := rect_tail_bound h.normal (h.outer ht) u
  have hr := rect_tail_bound h.normal (f := fun j => ∑ i ∈ u, coords b A i j * coords b T j i)
    (fun v => by
      rw [Finset.sum_comm]
      exact (h.rect ht u v).trans
        (mul_le_of_le_one_left (Real.sqrt_nonneg _) (h.normal.sqrt_le u))) u
  rw [(op_row_sum b A T u).tsum_eq,Finset.sum_comm (s := u) (t := u)] at hr
  rw [pairing,← sub_add_sub_cancel _ (∑ i ∈ u, inner ℂ (b.vec i) (A (T (b.vec i)))), two_mul]
  exact (norm_add_le _ _).trans (add_le_add hl hr)

/-- Dual trace norm, used on differences whose trace pairings are summable
and bounded as proved below. -/
def dualTrace (b : ONBasis I H) (D : H →L[ℂ] H) :=
  sSup {x : ℝ | ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ x = ‖pairing b D T‖}

def back (u : ONBasis (Space B S) H) (A : H →L[ℂ] H) (w : Window B S) :=
  place u (inc w) (approxState (coords u A) w)

variable {u : ONBasis (Space B S) H} {w : Window B S}

theorem OpState.back_trace (h : OpState u A) (ht : ‖T‖ ≤ 1) (w : Window B S) :
    HasSum (fun i => inner ℂ (u.vec i) ((A - back u A w) (T (u.vec i))))
      (pairing u A T - (approxState (coords u A) w * cut (coords u T) w).trace) := by
  have hs := (h.trace_contract ht).sub (place_hasSum u (inc w) (approxState (coords u A) w) T)
  apply hs.congr_fun
  intro i
  exact inner_sub_right _ _ _

theorem OpState.dual_estimate (h : OpState u A) (hp : 0 < weight (prior (coords u A)) w.1)
    (ht : ‖T‖ ≤ 1) :
    ‖pairing u (A - back u A w) T‖ ≤ err (loss (coords u A) w) := by
  classical
  let X := coords u A
  let D := target (prior X) w.1
  let R : State w.1 w.2 := fromBlocks (D - marg (cut X w)) 0 0 0
  have hr : R.PosSemidef := vacuum_psd (h.normal.dominates w hp)
  have mass : R.trace.re = loss X w := by
    unfold R D loss
    rw [trace_fromBlocks,Matrix.trace_zero,add_zero,Matrix.trace_sub,marg_trace,
      h.normal.receiver.trace_target hp,Complex.sub_re,Complex.one_re]
  have hc : ‖(R * cut (coords u T) w).trace‖ ≤ loss X w :=
    (contract_trace hr u (inc w) ht).trans_eq mass
  have hi : ‖pairing u A T - (cut X w * cut (coords u T) w).trace‖ ≤
      2 * Real.sqrt (loss X w) := by
    rw [cut_expect,loss,cut_mass]
    exact h.square ht (kept w)
  have eq : pairing u (A - back u A w) T =
      pairing u A T - ((cut X w + R) * cut (coords u T) w).trace :=
    (h.back_trace ht w).tsum_eq
  rw [eq,add_mul,Matrix.trace_add,← sub_sub]
  exact (norm_sub_le _ _).trans (add_le_add hi hc)

theorem OpState.dual_bound (h : OpState u A) (hp : 0 < weight (prior (coords u A)) w.1) :
    0 ≤ dualTrace u (A - back u A w) ∧
      dualTrace u (A - back u A w) ≤ err (loss (coords u A) w) := by
  let L := {x : ℝ | ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧ x = ‖pairing u (A - back u A w) T‖}
  have hz : ‖pairing u (A - back u A w) 0‖ ∈ L := ⟨0,by simp,rfl⟩
  have hb : ∀ x ∈ L, x ≤ err (loss (coords u A) w) := by
    rintro _ ⟨T,ht,rfl⟩
    exact h.dual_estimate hp ht
  exact ⟨le_csSup_of_le ⟨_,hb⟩ hz (norm_nonneg _),csSup_le ⟨_,hz⟩ hb⟩

theorem OpState.trace_norm_limit (h : OpState u A) :
    Tendsto (fun w => dualTrace u (A - back u A w)) atTop (𝓝 0) := by
  have hz := h.normal.receiver.positive_windows (S := S)
  exact squeeze_zero' (hz.mono (fun _ hp => (h.dual_bound hp).1))
    (hz.mono (fun _ hp => (h.dual_bound hp).2)) h.normal.err_limit

end Light.Inf
end
end IllDual

/-! ## 59. IllTogether -/
section IllTogether
/-! Simultaneous finite replacements. In addition to the relaxed unit-cost
bound, even the original energy weights on the retained levels are respected.
All inputs use the same windows, with no message-dependent postselection. -/
noncomputable section
namespace Light.Inf
open Filter Topology Matrix Density
open scoped ComplexOrder
variable {I K B S J Y : Type}

variable {e : ℝ} {w : S → ℝ} {a : Window B S} {X Z : State B S}

theorem retained_cost (h : Normal X) (gap : ∀ s, 1 ≤ w s) (hc : Energy X w e)
    (a : Window B S) :
    cost (approxState X a) (fun s => w s.val) ≤ e := by
  let f : (a.2 × a.1) ↪ S × B :=
    (Function.Embedding.subtype _).prodMap (Function.Embedding.subtype _)
  obtain ⟨v,hv,le⟩ := hc
  have hn (p : S × B) : 0 ≤ w p.1 * used X p :=
    mul_nonneg (zero_le_one.trans (gap _)) (h.nn _)
  have hh := hv.summable.sum_le_tsum (Finset.univ.map f) (fun i _ => hn i)
  rw [Finset.sum_map,hv.tsum_eq] at hh
  rw [approxState,repair_cost]
  exact hh.trans le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {b : ONBasis (Space B S) H} {A C T : H →L[ℂ] H}

theorem back_finite (b : ONBasis (Space B S) H) (A : H →L[ℂ] H) (a : Window B S) :
    ∃ V : Submodule ℂ H, FiniteDimensional ℂ V ∧ ∀ x, back b A a x ∈ V :=
  place_finite _ _ _

theorem OpState.back_normal (h : OpState b A)
    (hp : 0 < weight (prior (coords b A)) a.1) :
    OpState b (back b A a) :=
  place_state _ _ _ (h.normal.approx_psd hp) (h.normal.approx_trace hp)

theorem Inputs.weighted [DecidableEq B] [DecidableEq S]
    (h : Inputs b A C e w) (ht : OpEffect T)
    (hp : 0 < weight (prior (coords b A)) a.1) :
    Admissible (approxState (coords b A) a) (approxState (coords b C) a)
      (cut (coords b T) a) e (fun s => w s.val) := by
  have g := h.valid.admissible (ht.matrix b) hp
  exact ⟨g.first,g.second,g.first_tr,g.second_tr,g.effect,g.complement,g.prior,
    fun s => h.gap s.val,retained_cost h.left.normal h.gap h.capA a,
    retained_cost h.right.normal h.gap h.capC a⟩

variable [CompleteSpace H]

/-- Trace-norm approximation of a pair in the original space. Each finite
matrix is displayed on its own retained coordinates in the first conjunct.
The embedded replacements are finite rank by back_finite. -/
theorem Inputs.approximation [DecidableEq B] [DecidableEq S]
    (h : Inputs b A C e w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : Window B S in atTop,
      (∀ T : H →L[ℂ] H, OpEffect T →
        Admissible (approxState (coords b A) a) (approxState (coords b C) a)
          (cut (coords b T) a) e (fun s => w s.val)) ∧
      (RankTwo (prior (coords b A)) → (marg (approxState (coords b A) a)).rank ≤ 2) ∧
      OpState b (back b A a) ∧ OpState b (back b C a) ∧
      dualTrace b (A - back b A a) < ε ∧ dualTrace b (C - back b C a) < ε := by
  filter_upwards [h.left.normal.receiver.positive_windows (S := S),
    h.left.trace_norm_limit.eventually (gt_mem_nhds he),
    h.right.trace_norm_limit.eventually (gt_mem_nhds he)] with a hp ha hc
  have hz : 0 < weight (prior (coords b C)) a.1 := h.shared ▸ hp
  exact ⟨fun _ ht => h.weighted ht hp,fun hr => approx_rank hr a,h.left.back_normal hp,
    h.right.back_normal hz,ha,hc⟩

/-- Explicit passage, including convergence of the observed score at the
original energy budget, suitable for applying any closed score bound. -/
theorem Inputs.score_approximation [DecidableEq B] [DecidableEq S]
    (h : Inputs b A C e w) (ht : OpEffect T) {ε : ℝ} (he : 0 < ε) :
    ∃ a : Window B S,
      Admissible (approxState (coords b A) a) (approxState (coords b C) a)
        (cut (coords b T) a) e (fun s => w s.val) ∧
      (RankTwo (prior (coords b A)) → (marg (approxState (coords b A) a)).rank ≤ 2) ∧
      |probability (approxState (coords b A) a) (approxState (coords b C) a)
        (cut (coords b T) a) - opScore b A C T| < ε ∧
      dualTrace b (A - back b A a) < ε ∧ dualTrace b (C - back b C a) < ε := by
  have hl := h.valid.score_limit (ht.matrix b)
  rw [← op_score_eq] at hl
  obtain ⟨a,⟨hadm,hr,_,_,h1,h2⟩,hv⟩ :=
    ((h.approximation he).and (Metric.tendsto_nhds.mp hl ε he)).exists
  exact ⟨a,hadm T ht,hr,by rwa [Real.dist_eq] at hv,h1,h2⟩

end Light.Inf
end
end IllTogether

section Tradeoff
/-! ## 60. Joint scores at arbitrary energies
A single pair is used for forced guessing and unambiguous decoding.
The output alphabet is finite, with randomised classical decisions allowed. -/
set_option autoImplicit false
noncomputable section
namespace Light
variable {J : Type} [Fintype J] {P Q : J → ℝ} {e r W U : ℝ}

theorem Criterion.guess_limit (he : 0 ≤ e) (hl : e ≤ threeLimit) (hc : Criterion e r P Q) (hr : 0 ≤ r) (hu : r ≤ e)
    (g : J → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1) :
    2*guessRate P Q g - 1 ≤ threeAt e r := by
  obtain ⟨_,_,hP,hQ,p,q,hp,hq,sp,sq,h⟩ := hc
  let u : J → ℝ := fun j => g j*p j+(1-g j)*q j
  let v : J → ℝ := fun j => g j*q j+(1-g j)*p j
  have u0 : ∀ j, 0 ≤ u j := fun j => add_nonneg (mul_nonneg (hg j).1 (hp j).1)
    (mul_nonneg (sub_nonneg.mpr (hg j).2) (hq j).1)
  have v0 : ∀ j, 0 ≤ v j := fun j => add_nonneg (mul_nonneg (hg j).1 (hq j).1)
    (mul_nonneg (sub_nonneg.mpr (hg j).2) (hp j).1)
  have hh : (1-e-r-Real.sqrt (e^2-r^2))^2 ≤ (∑ j, u j)*(∑ j, v j) := by
    have hf := three_overlap he hl hr hu
    apply (Real.le_sqrt hf (mul_nonneg (Finset.sum_nonneg fun i _ => u0 i)
      (Finset.sum_nonneg fun i _ => v0 i))).mp
    refine h.trans (le_trans ?_ (sum_sqrt_product u v u0 v0))
    apply Finset.sum_le_sum
    intro j _
    refine Real.sqrt_le_sqrt ?_
    unfold u v
    linarith only [mul_nonneg (mul_nonneg (hg j).1 (sub_nonneg.mpr (hg j).2))
      (sq_nonneg (p j-q j))]
  have huv : (∑ j, u j)+(∑ j, v j)=2*(1-r) := by
    rw [← Finset.sum_add_distrib]
    have eq : ∀ j, u j+v j = p j+q j := by intro j; unfold u v;ring
    simp only [eq,Finset.sum_add_distrib,sp,sq]
    ring
  have hscore : 2*guessRate P Q g ≤ (∑ j, u j)+2*r := by
    have ht : (∑ j, (g j*P j+(1-g j)*Q j)) ≤ ∑ j, (u j+(P j-p j)+(Q j-q j)) := by
      apply Finset.sum_le_sum
      intro j _
      unfold u
      linarith only [mul_nonneg (sub_nonneg.mpr (hg j).2) (sub_nonneg.mpr (hp j).2),
        mul_nonneg (hg j).1 (sub_nonneg.mpr (hq j).2)]
    unfold guessRate
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,hP,hQ,sp,sq] at ht ⊢
    linarith only [ht]
  have hu' : (∑ j, u j)-(1-r) ≤
      Real.sqrt ((1-r)^2-(1-e-r-Real.sqrt (e^2-r^2))^2) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hh,congrArg (fun x => x*(∑ j, u j)) huv]
  unfold threeAt
  linarith only [hu',hscore]

theorem Criterion.answer_limit (hc : Criterion e r P Q)
    (w : J → ℝ) (hw : NoErrors P Q w) :
    answerRate P Q w ≤ e+r+Real.sqrt (e^2-r^2) := by
  obtain ⟨_,_,hP,hQ,p,q,hp,hq,_,_,h⟩ := hc
  have he : (∑ j, w j*(P j+Q j)) + 2*(∑ j, Real.sqrt (p j*q j)) ≤
      (∑ j, P j)+(∑ j, Q j) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨_,hw1,hz⟩ := hw j
    have hp0 := (hp j).1
    have hq0 := (hq j).1
    have hp1 := (hp j).2
    have hq1 := (hq j).2
    have hsum : 0 ≤ P j+Q j := by linarith
    rcases hz with hz|hz|hz
    · have hj : Real.sqrt (p j*q j) ≤ (p j+q j)/2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith,by nlinarith [sq_nonneg (p j-q j)]⟩
      rw [hz,zero_mul]
      linarith
    · rw [show p j=0 by linarith,zero_mul,Real.sqrt_zero,mul_zero,add_zero]
      exact mul_le_of_le_one_left hsum hw1
    · rw [show q j=0 by linarith,mul_zero,Real.sqrt_zero,mul_zero,add_zero]
      exact mul_le_of_le_one_left hsum hw1
  unfold answerRate
  linarith only [h,hP,hQ,he]

/-- Use one setting for forced guessing and the other for an error-free answer. -/
def JointScores (e W U : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (P Q : Bool → K → ℝ) (g w : K → ℝ),
    Inf.Laws e P Q ∧ (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧
    NoErrors (P true) (Q true) w ∧ guessRate (P false) (Q false) g = W ∧
    answerRate (P true) (Q true) w = U

def firstLaw (W U : ℝ) (y : Bool) : Fin 3 → ℝ :=
  if y then carefulP U else ![W,1-W,0]
def secondLaw (W U : ℝ) (y : Bool) : Fin 3 → ℝ :=
  if y then carefulQ U else ![1-W,W,0]

theorem joint_of_laws (h : Inf.Laws e (firstLaw W U) (secondLaw W U)) :
    JointScores e W U := by
  refine ⟨Fin 3,inferInstance,_,_,decideZero,declaring,h,forced_scores.1,
    (careful_scores U).1,?_,(careful_scores U).2⟩
  norm_num [guessRate,firstLaw,secondLaw,Fin.sum_univ_three,decideZero]

theorem forced_list (he : 0 ≤ e) (hl : e ≤ threeLimit)
    (hr : 0 ≤ r) (hu : r ≤ e) (hw : 1/2 ≤ W) (hw' : W ≤ 1)
    (hs : 2*W-1 ≤ threeAt e r) :
    Criterion e r (firstLaw W U false) (secondLaw W U false) := by
  have hle := threeLimit_bounds.2
  have ha : 0 ≤ W-r := by linarith
  have hb : 0 ≤ 1-W := by linarith
  have h0 : 0 ≤ W := by linarith
  let f := 1-e-r-Real.sqrt (e^2-r^2)
  have hf : 0 ≤ f := three_overlap he hl hr hu
  have fx : f ≤ 1-2*r := by unfold f; linarith [Real.sqrt_nonneg (e^2-r^2)]
  have hn : r^2 ≤ (1-r)^2-f^2 := by
    nlinarith [mul_nonneg hf (sub_nonneg.mpr (show f ≤ 1 by linarith))]
  have ht : (2*W-1-r)^2 ≤ (1-r)^2-f^2 := by
    rcases le_total (2*W-1-r) 0 with a | a
    · nlinarith [sq_le_sq' (show -r ≤ 2*W-1-r by linarith) (show 2*W-1-r ≤ r by linarith)]
    · have hn' : 0 ≤ (1-r)^2-f^2 := (sq_nonneg _).trans hn
      have ha' : 2*W-1-r ≤ Real.sqrt ((1-r)^2-f^2) := by
        unfold threeAt at hs
        unfold f
        linarith
      exact (Real.le_sqrt a hn').mp ha'
  refine ⟨?_,?_,?_,?_,![W-r,1-W,0],![1-W,W-r,0],?_,?_,?_,?_,?_⟩
  · intro j; fin_cases j <;> norm_num [firstLaw] <;> linarith
  · intro j; fin_cases j <;> norm_num [secondLaw] <;> linarith
  · norm_num [firstLaw,Fin.sum_univ_three]
  · norm_num [secondLaw,Fin.sum_univ_three]
  · intro j; fin_cases j <;> constructor <;> norm_num [firstLaw] <;> linarith
  · intro j; fin_cases j <;> constructor <;> norm_num [secondLaw] <;> linarith
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
  · have hz : f/2 ≤ Real.sqrt ((W-r)*(1-W)) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    norm_num [Fin.sum_univ_three]
    rw [mul_comm (1-W) (W-r)]
    unfold f at hz
    linarith

theorem careful_list (hr : 0 ≤ r) (hu : r ≤ e) (hl : e ≤ threeLimit)
    (h0 : 0 ≤ U) (h1 : U ≤ 1) (hs : U ≤ e+r+Real.sqrt (e^2-r^2)) :
    Criterion e r (firstLaw W U true) (secondLaw W U true) := by
  let a := max r U
  have ha : r ≤ a := le_max_left _ _
  have hb : U ≤ a := le_max_right _ _
  have hc : a ≤ 1 := max_le (by linarith [threeLimit_bounds.2]) h1
  have hd : a-r ≤ U := by
    have ha' : a ≤ U+r := max_le (by linarith) (by linarith)
    linarith
  have hx : a ≤ e+r+Real.sqrt (e^2-r^2) :=
    max_le (by linarith [Real.sqrt_nonneg (e^2-r^2)]) hs
  change Criterion e r (carefulP U) (carefulQ U)
  refine ⟨?_,?_,?_,?_,![a-r,0,1-a],![0,a-r,1-a],?_,?_,?_,?_,?_⟩
  · intro j; fin_cases j <;> norm_num [carefulP] <;> linarith
  · intro j; fin_cases j <;> norm_num [carefulQ] <;> linarith
  · norm_num [carefulP,Fin.sum_univ_three]
  · norm_num [carefulQ,Fin.sum_univ_three]
  · intro j; fin_cases j <;> constructor <;> norm_num [carefulP] <;> linarith
  · intro j; fin_cases j <;> constructor <;> norm_num [carefulQ] <;> linarith
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
  · norm_num [Fin.sum_univ_three]
    rw [← pow_two, Real.sqrt_sq (sub_nonneg.mpr hc)]
    linarith

theorem joint_region (he : 0 ≤ e) (hl : e ≤ threeLimit)
    (hw : 1/2 ≤ W) (hw' : W ≤ 1) (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    JointScores e W U ↔ ∃ r, 0 ≤ r ∧ r ≤ e ∧
      W ≤ (1+threeAt e r)/2 ∧ U ≤ e+r+Real.sqrt (e^2-r^2) := by
  constructor
  · rintro ⟨K,_,P,Q,g,w,h,hg,hu,rfl,rfl⟩
    obtain ⟨r,hr,hle,hq⟩ := (Inf.laws_criterion he hl).mp h
    exact ⟨r,hr,hle,by linarith [(hq false).guess_limit he hl hr hle g hg],
      (hq true).answer_limit w hu⟩
  · rintro ⟨r,hr,hle,hg,ha⟩
    apply joint_of_laws
    refine (Inf.laws_criterion he hl).mpr ⟨r,hr,hle,fun y => ?_⟩
    cases y
    · exact forced_list he hl hr hle hw hw' (by linarith)
    · exact careful_list hr hle hl h0 h1 ha

theorem joint_perfect (hl : threeLimit ≤ e)
    (hw : 1/2 ≤ W) (hw' : W ≤ 1) (h0 : 0 ≤ U) (h1 : U ≤ 1) :
    JointScores e W U := by
  apply joint_of_laws
  apply (Inf.laws_above hl).mpr
  intro y
  cases y <;> refine ⟨?_,?_,?_,?_⟩
  all_goals first
    | intro j; fin_cases j <;> norm_num [firstLaw,secondLaw,carefulP,carefulQ] <;> linarith
    | norm_num [firstLaw,secondLaw,carefulP,carefulQ,Fin.sum_univ_three]

end Light
end
end Tradeoff
