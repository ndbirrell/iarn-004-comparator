import Solution

/-!
# IARN-004 | Finite separation of binary and ternary readouts

Private verification source for N D Birrell. Substantial AI assistance.
Based on IARN-001 v1 and the finite-game and real-algebra pilot.
Search for `theorem finite_separation` and `theorem strict_separation`. The statement uses the
definitions at the beginning of the file. Sections retain their descriptive
headings so all reductions can be traced without generated code.
-/

/-! ## 01 · Source -/

/- IARN-004. Core definitions. All single-setting alphabets are finite. -/
set_option autoImplicit false
noncomputable section
namespace Iarn4
open EnergyBit
open scoped ComplexOrder
variable {B S Y J : Type} [Fintype J]

def Fit (e r t : ℝ) (P Q : J → ℝ) : Prop :=
  (∀ j, 0 ≤ P j) ∧ (∀ j, 0 ≤ Q j) ∧ (∑ j, P j) = 1 ∧ (∑ j, Q j) = 1 ∧
  ∃ p q : J → ℝ, (∀ j, 0 ≤ p j ∧ p j ≤ P j) ∧ (∀ j, 0 ≤ q j ∧ q j ≤ Q j) ∧
    (∑ j, p j) = 1-r+t ∧ (∑ j, q j) = 1-r-t ∧
    1-e-r-Real.sqrt (e^2-r^2) ≤ ∑ j, Real.sqrt (p j*q j)

def Common (e : ℝ) (P Q : Y → J → ℝ) : Prop :=
  ∃ r t : ℝ, |t| ≤ r ∧ r ≤ e ∧ ∀ y, Fit e r t (P y) (Q y)

def meanInputs (e : ℝ) (X Z : Joint B S) : Prop :=
  X.PosSemidef ∧ HasSum (fun i => (X i i).re) 1 ∧
  Z.PosSemidef ∧ HasSum (fun i => (Z i i).re) 1 ∧
  marginal X = marginal Z ∧
  (∑' p : S × B, (X (.inr p) (.inr p)).re) +
    (∑' p : S × B, (Z (.inr p) (.inr p)).re) ≤ 2*e

def Physical (e : ℝ) (P Q : Y → J → ℝ) : Prop :=
  ∃ (B S : Type) (_ : DecidableEq B) (_ : DecidableEq S)
    (X Z : Joint B S) (T : Y → J → Joint B S),
    meanInputs e X Z ∧ (∀ y j, (T y j).PosSemidef) ∧ (∀ y, ∑ j, T y j = 1) ∧
    (∀ y j, P y j = prob X (T y j)) ∧ (∀ y j, Q y j = prob Z (T y j))

end Iarn4
end

/-! ## 02 · Framework -/

set_option autoImplicit false
noncomputable section
namespace Iarn4
variable {Y J : Type} [Fintype J]

def Two (e : ℝ) (P Q : Y → J → ℝ) : Prop :=
  ∀ i j : Y, Physical e (fun b : Bool => P (if b then i else j))
    (fun b : Bool => Q (if b then i else j))

def Valid [Fintype Y] (w : Y → ℝ) (S T : Y → J → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i j, |S i j| ≤ 1) ∧ (∀ i j, |T i j| ≤ 1)

def Pay [Fintype Y] (w : Y → ℝ) (S T P Q : Y → J → ℝ) : ℝ :=
  ∑ i, w i * ((∑ j, (S i j * P i j + T i j * Q i j))/2)

def Bin (e r t p q : ℝ) := Fit e r t ![1-p,p] ![q,1-q]

def BinaryCore : Prop := ∀ {Y : Type} [Fintype Y] {e : ℝ}, 0 < e →
  e < Real.sqrt 2 - 1 → ∀ p q : Y → ℝ,
  (∀ i, 0 ≤ p i ∧ 0 ≤ q i ∧ p i + q i ≤ 1) →
  (∀ i j, ∃ r t : ℝ, |t| ≤ r ∧ r ≤ e ∧ Bin e r t (p i) (q i) ∧ Bin e r t (p j) (q j)) →
  ∃ (r t g : ℝ) (U V : Y → ℝ), |t| ≤ r ∧ r ≤ e ∧ g < 0.000194 ∧
    ∀ i, Bin e r t (U i) (V i) ∧ p i ≤ U i ∧ q i ≤ V i ∧ U i-p i+(V i-q i) ≤ g

def BinaryBound : Prop := ∀ {Y : Type} [Fintype Y] {e : ℝ} {P Q : Y → Fin 2 → ℝ},
  0 ≤ e → Two e P Q → ∃ U V, Physical e U V ∧
    ∀ w S T, Valid w S T → Pay w S T P Q - Pay w S T U V < 0.000194

def TernaryGap : Prop :=
  ∃ P Q : Fin 3 → Fin 3 → ℝ, Two (11/200) P Q ∧
    (P 0 2 = 0 ∧ Q 0 2 = 0 ∧ P 1 2 = 0 ∧ Q 1 2 = 0 ∧ ∀ j, 0 < P 2 j ∧ 0 < Q 2 j) ∧
    (∃ w S T, Valid w S T ∧ ∀ U V, Physical (11/200) U V →
      3/6250 ≤ Pay w S T P Q - Pay w S T U V) ∧
    (∃ U V, Physical (11/200) U V ∧ ∀ w S T, Valid w S T →
      Pay w S T P Q - Pay w S T U V ≤ 3/6250)
end Iarn4
end

/-! ## 03 · Nec -/

/-!
# Necessity under a mean excitation constraint

We use the finite readout and normal approximation lemmas of IARN-001.
The two excitation masses remain separate throughout the finite argument.
The radius and imbalance are chosen together, before any setting is read.
-/

set_option autoImplicit false
noncomputable section
namespace Iarn4

variable {Y J : Type} [Fintype J]

section Amplitudes
open Light Light.Game Light.Laws LinearMap
variable {B S O E I : Type} [Fintype B] [Fintype S] [Fintype O] [Fintype I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The diagonal vacuum difference controls the imbalance. Equal receiver
marginals and Cauchy-Schwarz control the radius and excited overlap. -/
private theorem budget_info {x y : B → E} {a b : S × B → E} {e : ℝ}
    (hx : mass x + mass a = 1) (hy : mass y + mass b = 1)
    (hcost : mass a + mass b ≤ 2*e)
    (cm : ∀ i j, marginal x a i j = marginal y b i j) :
    |(mass a - mass b)/2| ≤ radius x y ∧ radius x y ≤ e ∧
    ∑ i, ‖a i‖ * ‖b i‖ ≤ Real.sqrt (e^2 - (radius x y)^2) := by
  have hd : ∑ i, difference x y i = -(mass a - mass b) := by
    simp only [difference, Finset.sum_sub_distrib]
    change mass x - mass y = _
    linarith only [hx,hy]
  have hlow : |(mass a - mass b)/2| ≤ radius x y := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_neg (mass a - mass b),
      ← hd, radius]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  have hu : 2*radius x y ≤ ∑ i, |‖a i‖^2 - ‖b i‖^2| := by
    unfold radius
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), Fintype.sum_prod_type,
      Finset.sum_comm (s := (Finset.univ : Finset S))]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := congrArg Complex.re (cm i i)
    simp only [marginal, Complex.add_re, Complex.re_sum, inner_sq_re] at hi
    have t : difference x y i = -(∑ s, (‖a (s,i)‖^2 - ‖b (s,i)‖^2)) := by
      unfold difference
      rw [Finset.sum_sub_distrib]
      linarith only [hi]
    rw [t, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hr := (abs_nonneg _).trans hlow
  have hsq := (pow_le_pow_left₀ (by positivity) hu 2).trans (abs_sq_cs a b)
  have hn := add_nonneg (mass_ge a) (mass_ge b)
  have hc := pow_le_pow_left₀ hn hcost 2
  have he : 0 ≤ e := by linarith only [hn, hcost]
  refine ⟨hlow, le_of_sq_le_sq ?_ he, Real.le_sqrt_of_sq_le ?_⟩
  · linarith only [hsq, hc, sq_nonneg (∑ i, ‖a i‖ * ‖b i‖)]
  · linarith only [hsq, hc]

variable [FiniteDimensional ℂ E]

/-- The norm-one case of two-sided interpolation has no equal-mass
hypothesis. The sign of each diagonal difference suffices. -/
private theorem contraction {x y : B → E} (hd : Diag x y) :
    ∃ W : E →ₗ[ℂ] E,
      (∀ i, 0 ≤ difference x y i → W (x i) = y i) ∧
      (∀ i, difference x y i < 0 → adjoint W (y i) = x i) ∧
      ∀ u, ‖W u‖ ≤ 1 * ‖u‖ := by
  classical
  let p (i : B) := 0 ≤ difference x y i
  let m (i : B) := difference x y i < 0
  let a (i : Subtype p) := x i
  let b (i : Subtype p) := y i
  let c (i : Subtype m) := x i
  let d (i : Subtype m) := y i
  have p1 (i : Subtype p) : (1-(1:ℝ)^2)*mass a ≤ difference a b i := by
    rw [one_pow, sub_self, zero_mul]
    exact i.property
  have p2 (i : Subtype m) : (1-(1:ℝ)^2)*mass d ≤ difference d c i := by
    rw [one_pow, sub_self, zero_mul]
    exact sub_nonneg.mpr (sub_neg.mp (show difference x y i < 0 from i.property)).le
  obtain ⟨W,pos,neg,hW⟩ := completion a b c d 1 one_pos
    (cmp a b (fun i j h => hd i j (fun he => h (Subtype.ext he))) 1 one_pos le_rfl p1)
    (cmp d c (fun i j h => (hd i j (fun he => h (Subtype.ext he))).symm) 1 one_pos le_rfl p2)
    (fun i j => hd i j (by
      intro hs
      have ni : 0 ≤ difference x y i := i.property
      rw [hs] at ni
      exact (not_lt.mpr ni) j.property))
  exact ⟨W, fun i hi => pos ⟨i,hi⟩, fun i hi => neg ⟨i,hi⟩, hW⟩

private theorem fit_readout {p q : I → StrongDual ℂ E} {u : I → ℝ}
    {x y : B → E} {a b : S × B → E} {e : ℝ}
    (hp : Balanced p) (hq : Balanced q) (rel : ∀ i, Related (p i) (q i) x y (u i))
    (hx : mass x + mass a = 1) (hy : mass y + mass b = 1)
    (hcost : mass a + mass b ≤ 2*e)
    (hpen : ∑ i, ‖a i‖ * ‖b i‖ ≤ Real.sqrt (e^2 - (radius x y)^2))
    {U V : J × O → E} (out : Readout (joinR x a) (joinR y b) U V)
    {P Q : J → ℝ} (PP : ∀ j, P j = ∑ k, ‖U (j,k)‖^2)
    (QQ : ∀ j, Q j = ∑ k, ‖V (j,k)‖^2) :
    Fit e (radius x y) ((mass a - mass b)/2) P Q := by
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
    linarith only [hx,hy]
  · rw [Finset.sum_comm]
    simp_rw [mg]
    rw [Finset.sum_add_distrib,hq.budget_sum,cs0]
    linarith only [hx,hy]
  · have t := (Finset.sum_le_sum (s := Finset.univ) (fun i _ => ov i)).trans
      (combine f g (fun i j => (hf i j).1) (fun i j => (hg i j).1))
    rw [Finset.sum_sub_distrib,cs0] at t
    have pr := (price_sum hp hq a b).trans hpen
    linarith only [hx,hy,hcost,pr,t]

private def AllReadouts (x y : B → E) (a b : S × B → E) (P Q : Y → J → ℝ) : Prop :=
  ∀ t : Y, ∃ (O : Type) (_ : Fintype O) (U V : J × O → E),
    Readout (joinR x a) (joinR y b) U V ∧
    (∀ j, P t j = ∑ k, ‖U (j,k)‖^2) ∧ (∀ j, Q t j = ∑ k, ‖V (j,k)‖^2)

private theorem common_diagonal {x y : B → E} {a b : S × B → E} {e : ℝ}
    {P Q : Y → J → ℝ}
    (hx : mass x + mass a = 1) (hy : mass y + mass b = 1)
    (hcost : mass a + mass b ≤ 2*e)
    (cm : ∀ i j, marginal x a i j = marginal y b i j)
    (hd : Diag x y) (m : AllReadouts x y a b P Q) : Common e P Q := by
  obtain ⟨hl,hu,hpen⟩ := budget_info hx hy hcost cm
  refine ⟨radius x y,(mass a - mass b)/2,hl,hu,?_⟩
  obtain ⟨W,wi,wj,hw⟩ := contraction hd
  obtain ⟨n,p,q,s,hs,pi,qi,hp,hq⟩ := frame W hw
  have rel (i : Fin n) : Related (p i) (q i) x y (s i) := by
    refine ⟨hs i,?_,?_⟩
    · intro j hj
      rw [← wi j hj,pi]
    · intro j hj
      rw [← wj j hj,qi]
  intro t
  obtain ⟨O,instO,U,V,ho,pp,qq⟩ := m t
  exact fit_readout (p := p) (q := q) hp hq rel hx hy hcost hpen ho pp qq

omit [FiniteDimensional ℂ E] in
private theorem rotate_same [DecidableEq B] (R : Matrix.unitaryGroup B ℂ)
    {x y : B → E} {a b : S × B → E} {U V : J × O → E}
    (h : Same (joinR x a) (joinR y b) U V) :
    Same (joinR (changeBasis R x) (changeExcited R a))
      (joinR (changeBasis R y) (changeExcited R b)) U V := by
  intro L
  rw [← h, corr_join, corr_join, corr_changeBasis, corr_changeExcited]

private theorem common_amplitudes [DecidableEq B] {x y : B → E} {a b : S × B → E} {e : ℝ}
    {P Q : Y → J → ℝ}
    (hx : mass x + mass a = 1) (hy : mass y + mass b = 1)
    (hcost : mass a + mass b ≤ 2*e)
    (cm : marginalMat x a = marginalMat y b)
    (m : AllReadouts x y a b P Q) : Common e P Q := by
  obtain ⟨R,hR⟩ := Lgram_diagonal x y
  have ma : mass (changeExcited R a) = mass a := Same.mass_eq (corr_changeExcited R a a)
  have mb : mass (changeExcited R b) = mass b := Same.mass_eq (corr_changeExcited R b b)
  refine common_diagonal (a := changeExcited R a) (b := changeExcited R b)
    ?_ ?_ ?_ ?_ hR ?_
  · rw [ma, Same.mass_eq (corr_changeBasis R x x), hx]
  · rw [mb, Same.mass_eq (corr_changeBasis R y y), hy]
  · rwa [ma,mb]
  · intro i j
    rw [← marginalMat_apply, ← marginalMat_apply, marginalMat_change, marginalMat_change, cm]
  · intro t
    obtain ⟨O,instO,U,V,h,pp,qq⟩ := m t
    exact ⟨O,instO,U,V,⟨rotate_same R h.xx, rotate_same R h.yy,
      rotate_same R h.xy, rotate_same R h.yx⟩,pp,qq⟩

open Light.Density Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private theorem common_finite [DecidableEq B] [DecidableEq S]
    {M N : State B S} {T : Y → J → State B S} {e : ℝ}
    (hm : M.PosSemidef) (hn : N.PosSemidef)
    (hm1 : M.trace = 1) (hn1 : N.trace = 1) (hc : marg M = marg N)
    (hcost : cost M (fun _ => 1) + cost N (fun _ => 1) ≤ 2*e)
    (ht : ∀ y j, (T y j).PosSemidef) (ht1 : ∀ y, ∑ j, T y j = 1) :
    Common e (fun y j => (M * T y j).trace.re) (fun y j => (N * T y j).trace.re) := by
  obtain ⟨x,a,rfl⟩ := prepare M hm
  obtain ⟨z,b,rfl⟩ := prepare N hn
  rw [marg_joint,marg_joint] at hc
  rw [cost_joint,unit_energy,cost_joint,unit_energy] at hcost
  refine common_amplitudes ?_ ?_ hcost hc ?_
  · rw [← mass_join,← tr]
    change (joint x a).trace.re = _
    rw [hm1,Complex.one_re]
  · rw [← mass_join,← tr]
    change (joint z b).trace.re = _
    rw [hn1,Complex.one_re]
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

end Amplitudes

section Closure
open Set Filter Topology
variable {X : Type} [TopologicalSpace X]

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

private abbrev Rows (J : Type) := (J → Icc (0 : ℝ) 1) × (J → Icc (0 : ℝ) 1)

private def Retain (e r t : ℝ) (P Q : J → ℝ) (w : Rows J) : Prop :=
  (∀ j, (w.1 j : ℝ) ≤ P j) ∧ (∀ j, (w.2 j : ℝ) ≤ Q j) ∧
    (∑ j, (w.1 j : ℝ)) = 1-r+t ∧ (∑ j, (w.2 j : ℝ)) = 1-r-t ∧
    1-e-r-Real.sqrt (e^2-r^2) ≤ ∑ j, Real.sqrt ((w.1 j : ℝ)*(w.2 j : ℝ))

private theorem fit_box (e r t : ℝ) (P Q : J → ℝ) :
    Fit e r t P Q ↔ (∀ j, 0 ≤ P j) ∧ (∀ j, 0 ≤ Q j) ∧
      (∑ j, P j) = 1 ∧ (∑ j, Q j) = 1 ∧ ∃ w, Retain e r t P Q w := by
  constructor
  · rintro ⟨hp,hq,hP,hQ,p,q,hp',hq',hs,ht,hu⟩
    have hp1 (j : J) : p j ≤ 1 := by
      rw [← hP]
      exact (hp' j).2.trans (Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j))
    have hq1 (j : J) : q j ≤ 1 := by
      rw [← hQ]
      exact (hq' j).2.trans (Finset.single_le_sum (fun k _ => hq k) (Finset.mem_univ j))
    exact ⟨hp,hq,hP,hQ,(fun j => ⟨p j,(hp' j).1,hp1 j⟩, fun j => ⟨q j,(hq' j).1,hq1 j⟩),
      fun j => (hp' j).2, fun j => (hq' j).2, hs, ht, hu⟩
  · rintro ⟨hp,hq,hP,hQ,w,hw,hw',hs,ht,hu⟩
    exact ⟨hp,hq,hP,hQ,fun j => w.1 j,fun j => w.2 j,
      fun j => ⟨(w.1 j).property.1,hw j⟩, fun j => ⟨(w.2 j).property.1,hw' j⟩,hs,ht,hu⟩

/-- Projection of the two retained lists. Energy, radius, imbalance, and
the full laws can all vary continuously. -/
theorem closed_fit {e r t : X → ℝ} {P Q : X → J → ℝ}
    (he : Continuous e) (hr : Continuous r) (ht : Continuous t)
    (hp : ∀ j, Continuous fun x => P x j) (hq : ∀ j, Continuous fun x => Q x j) :
    IsClosed {x | Fit (e x) (r x) (t x) (P x) (Q x)} := by
  simp only [fit_box]
  refine closed_and (closed_forall fun j => isClosed_le continuous_const (hp j)) ?_
  refine closed_and (closed_forall fun j => isClosed_le continuous_const (hq j)) ?_
  refine closed_and (isClosed_eq (continuous_finsetSum _ fun i _ => hp i) continuous_const) ?_
  refine closed_and (isClosed_eq (continuous_finsetSum _ fun i _ => hq i) continuous_const) ?_
  apply closed_exists
  have h1 (j : J) : Continuous (fun z : X × Rows J => (z.2.1 j : ℝ)) := by fun_prop
  have h2 (j : J) : Continuous (fun z : X × Rows J => (z.2.2 j : ℝ)) := by fun_prop
  have he' : Continuous (fun z : X × Rows J => e z.1) := he.comp continuous_fst
  have hr' : Continuous (fun z : X × Rows J => r z.1) := hr.comp continuous_fst
  have ht' : Continuous (fun z : X × Rows J => t z.1) := ht.comp continuous_fst
  unfold Retain
  refine closed_and (closed_forall fun j =>
    isClosed_le (h1 j) ((hp j).comp continuous_fst)) ?_
  refine closed_and (closed_forall fun j =>
    isClosed_le (h2 j) ((hq j).comp continuous_fst)) ?_
  refine closed_and (isClosed_eq (continuous_finsetSum _ fun j _ => h1 j)
    ((continuous_const.sub hr').add ht')) ?_
  refine closed_and (isClosed_eq (continuous_finsetSum _ fun j _ => h2 j)
    ((continuous_const.sub hr').sub ht')) ?_
  exact isClosed_le
    (((continuous_const.sub he').sub hr').sub (((he'.pow 2).sub (hr'.pow 2)).sqrt))
    (continuous_finsetSum _ fun j _ => ((h1 j).mul (h2 j)).sqrt)

private abbrev LawPair (Y J : Type) := (Y → J → ℝ) × (Y → J → ℝ)
private abbrev Box (e : ℝ) := Icc 0 e × Icc (-e) e

/-- The same pair of scalars serves all settings, even in the limit of
a net of laws with varying preparation spaces. -/
theorem closed_common (e : ℝ) (Y J : Type) [Fintype J] :
    IsClosed {z : (Y → J → ℝ) × (Y → J → ℝ) | Common e z.1 z.2} := by
  have eq : ∀ z : LawPair Y J, Common e z.1 z.2 ↔
      ∃ u : Box e, |(u.2 : ℝ)| ≤ (u.1 : ℝ) ∧ ∀ y, Fit e u.1 u.2 (z.1 y) (z.2 y) := by
    intro z
    constructor
    · rintro ⟨r,t,hl,hu,h⟩
      exact ⟨(⟨r,(abs_nonneg t).trans hl,hu⟩,⟨t,abs_le.mp (hl.trans hu)⟩),hl,h⟩
    · rintro ⟨u,hl,h⟩
      exact ⟨u.1,u.2,hl,u.1.property.2,h⟩
  simp only [eq]
  apply closed_exists
  have hr : Continuous (fun z : LawPair Y J × Box e => (z.2.1 : ℝ)) := by fun_prop
  have ht : Continuous (fun z : LawPair Y J × Box e => (z.2.2 : ℝ)) := by fun_prop
  refine closed_and (isClosed_le ht.abs hr) (closed_forall fun y => ?_)
  exact closed_fit (e := fun _ => e) (P := fun z : LawPair Y J × Box e => z.1.1 y)
    (Q := fun z => z.1.2 y) continuous_const hr ht (fun j => by fun_prop) (fun j => by fun_prop)

private theorem common_limit {A : Type*} {F : Filter A} [F.NeBot]
    {P Q : A → Y → J → ℝ} {p q : Y → J → ℝ} {e : ℝ}
    (h : ∀ᶠ i in F, Common e (P i) (Q i))
    (hp : ∀ y j, Tendsto (fun i => P i y j) F (𝓝 (p y j)))
    (hq : ∀ y j, Tendsto (fun i => Q i y j) F (𝓝 (q y j))) :
    Common e p q := by
  have hp' : Tendsto P F (𝓝 p) := tendsto_pi_nhds.mpr fun y => tendsto_pi_nhds.mpr (hp y)
  have hq' : Tendsto Q F (𝓝 q) := tendsto_pi_nhds.mpr fun y => tendsto_pi_nhds.mpr (hq y)
  exact (closed_common e Y J).mem_of_tendsto (hp'.prodMk_nhds hq') h

end Closure

open Light.Inf Light.Density Filter
open scoped ComplexOrder
variable {e : ℝ} {P Q : Y → J → ℝ}

/-- The certificate is necessary at every energy. The finite windows
respect each original cost separately, so their mean respects the cap. -/
theorem necessary_all (h : Physical e P Q) : Common e P Q := by
  obtain ⟨B,S,b,s,X,Z,T,⟨hx,tx,hz,tz,hsame,hcost⟩,ht,hs,hp,hq⟩ := h
  rw [show P = _ from funext fun y => funext (hp y),
      show Q = _ from funext fun y => funext (hq y)]
  have pair : Pair X Z (max (∑' i, used X i) (∑' i, used Z i)) :=
    ⟨⟨hx,tx⟩,⟨hz,tz⟩,hsame,le_max_left _ _,le_max_right _ _⟩
  refine common_limit (F := (atTop : Filter (Window B S)))
    (P := fun w y j => observed X (T y j) w) (Q := fun w y j => observed Z (T y j) w)
    ?_ (fun y j => pair.first.converges (povm_effect (ht y) (hs y) j))
      (fun y j => pair.second.converges (povm_effect (ht y) (hs y) j))
  filter_upwards [pair.first.receiver.positive_windows (S := S)] with w hw
  have hw' : 0 < weight (prior Z) w.1 := pair.same ▸ hw
  exact common_finite (T := fun y j => cut (T y j) w)
    (pair.first.approx_psd hw) (pair.second.approx_psd hw')
    (pair.first.approx_trace hw) (pair.second.approx_trace hw') (pair.approx_prior w)
    ((add_le_add (pair.first.approx_cap w) (pair.second.approx_cap w)).trans hcost)
    (fun y j => (ht y j).submatrix _) (fun y => cut_povm (hs y) w)

/-- Restriction to the energy interval used for the equivalence. -/
theorem necessary (_he : 0 ≤ e) (_hc : e ≤ Real.sqrt 2 - 1)
    (h : Physical e P Q) : Common e P Q :=
  necessary_all h

end Iarn4
end

/-! ## 04 · Suff -/

/-! IARN-004. The two states can share a three-level receiver and a single
excited signal level. We adapt the correlations and POVM conversion of
Light.Sim and Light.Density to two different retained masses. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Iarn4
open Light Light.Sim
open scoped ComplexOrder

namespace Asym
variable {e r t : ℝ}

/-- Divide the two flag weights by their sum. At zero radius either
direction works, since both flag weights then vanish. -/
private theorem direction (ht : |t| ≤ r) :
    ∃ x y : ℝ, x^2+y^2 = 1 ∧ 2*r*x^2 = r+t ∧ 2*r*y^2 = r-t := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  by_cases hr : r = 0
  · have hz : t = 0 := by linarith
    exact ⟨1,0,by norm_num,by simp [hr,hz],by simp [hr,hz]⟩
  have hp : 0 < 2*r := by linarith [(le_trans (abs_nonneg _) ht).lt_of_ne (Ne.symm hr)]
  refine ⟨Real.sqrt ((r+t)/(2*r)),Real.sqrt ((r-t)/(2*r)),?_⟩
  rw [Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ r+t) hp.le),
      Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ r-t) hp.le)]
  rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',← add_div,
    show r+t+(r-t) = 2*r by ring,div_self hp.ne']
  exact ⟨rfl,rfl,rfl⟩

/-- For the two excited rows the entries have common signs in each
row. Their outer products differ only on the two flag diagonals. -/
private theorem rows (ht : |t| ≤ r) (hre : r ≤ e) :
    ∃ a b c d : ℝ,
      a^2+b^2 = e+t ∧ c^2+d^2 = e-t ∧
      a^2-c^2 = r+t ∧ d^2-b^2 = r-t ∧ a*b = c*d ∧
      a*c+b*d = Real.sqrt (e^2-r^2) := by
  obtain ⟨x,y,hxy,hx,hy⟩ := direction ht
  have hr := le_trans (abs_nonneg t) ht
  let u := Real.sqrt (e+r)
  let v := Real.sqrt (e-r)
  have hu : u^2 = e+r := Real.sq_sqrt (by linarith)
  have hv : v^2 = e-r := Real.sq_sqrt (by linarith)
  have huv : u*v = Real.sqrt (e^2-r^2) := by
    rw [show e^2-r^2 = (e+r)*(e-r) by ring,Real.sqrt_mul (by linarith : 0 ≤ e+r)]
  refine ⟨u*x,v*y,v*x,u*y,?_,?_,?_,?_,by ring,?_⟩
  · rw [mul_pow,mul_pow,hu,hv]
    linarith only [hx,congrArg ((e-r)*·) hxy]
  · rw [mul_pow,mul_pow,hv,hu]
    linarith only [hy,congrArg ((e-r)*·) hxy]
  · rw [mul_pow,mul_pow,hu,hv]
    linarith only [hx]
  · rw [mul_pow,mul_pow,hu,hv]
    linarith only [hy]
  · rw [← huv]
    linear_combination u*v*hxy

private theorem cross (u v s a b c d : ℝ) (L : Op) :
    corr (joinR (vac0 u s) (exc a b)) (joinR (vac1 v s) (exc (-c) (-d))) L =
      resp L (s^2-(a*c+b*d)) 0 ∧
    corr (joinR (vac1 v s) (exc (-c) (-d))) (joinR (vac0 u s) (exc a b)) L =
      resp L (s^2-(a*c+b*d)) 0 := by
  simp [corr,vac0,vac1,exc,joinR,Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_three, corr_amp, resp]
  constructor <;> ring

variable {Y J : Type} [Fintype J]

/-- The first two output coordinates contain the retained amplitudes.
The other two carry the respective residual probabilities. -/
private theorem output {u v s a b c d : ℝ} {P Q : J → ℝ} (h : Fit e r t P Q)
    (hf : 0 ≤ 1-e-r-Real.sqrt (e^2-r^2))
    (hu : u^2 = r-t) (hv : v^2 = r+t)
    (hm : s^2+a^2+b^2 = 1-r+t) (hn : s^2+d^2+c^2 = 1-r-t)
    (hf' : s^2-(a*c+b*d) = 1-e-r-Real.sqrt (e^2-r^2)) :
    ∃ U V : J × Fin 4 → F,
      Readout (joinR (vac0 u s) (exc a b)) (joinR (vac1 v s) (exc (-c) (-d))) U V ∧
      (∀ j, P j = ∑ k, ‖U (j,k)‖^2) ∧ (∀ j, Q j = ∑ k, ‖V (j,k)‖^2) := by
  obtain ⟨_,_,hP,hQ,p,q,hp,hq,hp',hq',hover⟩ := h
  obtain ⟨C,D,hcd,hc⟩ := choose_angle hf hover
  let U : J × Fin 4 → F := fun jk =>
    tile (Real.sqrt (p jk.1)) 0 (Real.sqrt (P jk.1 - p jk.1)) 0 jk.2
  let V : J × Fin 4 → F := fun jk =>
    tile (C*Real.sqrt (q jk.1)) (D*Real.sqrt (q jk.1)) 0 (Real.sqrt (Q jk.1 - q jk.1)) jk.2
  have hsq (j : J) : (C*Real.sqrt (q j))^2 + (D*Real.sqrt (q j))^2 = q j := by
    rw [mul_pow,mul_pow,← add_mul,hcd,Real.sq_sqrt (hq j).1,one_mul]
  have hxx (L : Op) : corr U U L = resp L (1-r+t) (r-t) := by
    rw [corr_aggregate U U p (fun j => P j - p j) L,Finset.sum_sub_distrib,hP,hp',
      show 1-(1-r+t) = r-t by ring]
    intro j
    dsimp only [U]
    rw [tile_corr]
    simp only [show (0:ℝ)^2 = 0 by norm_num,add_zero,← sq,Real.sq_sqrt (hp j).1,Real.sq_sqrt (sub_nonneg.mpr (hp j).2)]
  have hyy (L : Op) : corr V V L = resp L (1-r-t) (r+t) := by
    rw [corr_aggregate V V q (fun j => Q j - q j) L,Finset.sum_sub_distrib,hQ,hq',
      show 1-(1-r-t) = r+t by ring]
    intro j
    dsimp only [V]
    rw [tile_corr]
    simp only [show (0:ℝ)^2 = 0 by norm_num,zero_add,← sq,hsq,Real.sq_sqrt (sub_nonneg.mpr (hq j).2)]
  have hxy (L : Op) : corr U V L = resp L (s^2-(a*c+b*d)) 0 := by
    rw [corr_aggregate U V (fun j => C*Real.sqrt (p j*q j)) (fun _ => 0) L,
      ← Finset.mul_sum,hc,Finset.sum_const_zero,hf']
    intro j
    dsimp only [U,V]
    rw [tile_corr, Real.sqrt_mul (hp j).1]
    congr 1 <;> ring
  have hyx (L : Op) : corr V U L = resp L (s^2-(a*c+b*d)) 0 := by
    rw [corr_aggregate V U (fun j => C*Real.sqrt (p j*q j)) (fun _ => 0) L,
      ← Finset.mul_sum,hc,Finset.sum_const_zero,hf']
    intro j
    dsimp only [U,V]
    rw [tile_corr, Real.sqrt_mul (hp j).1]
    congr 1 <;> ring
  refine ⟨U,V,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro L
    rw [(input_self u s a b L).1,hm,hu,hxx]
  · intro L
    rw [(input_self v s d c L).2,hn,hv,hyy]
  · intro L
    rw [(cross u v s a b c d L).1,hxy]
  · intro L
    rw [(cross u v s a b c d L).2,hyx]
  · intro j
    dsimp only [U]
    rw [tile_mass,Real.sq_sqrt (hp j).1,Real.sq_sqrt (sub_nonneg.mpr (hp j).2)]
    ring
  · intro j
    dsimp only [V]
    rw [tile_mass,hsq,Real.sq_sqrt (sub_nonneg.mpr (hq j).2)]
    ring

open Light.Density Light.Inf

/-- The finite conversion only needs the sum of the two costs. The
choice of effects is made after fixing both normal states. -/
private theorem lift {P Q : Y → J → ℝ}
    (x z : Fin 3 → F) (a b : Unit × Fin 3 → F)
    (hx : mass x + mass a = 1) (hz : mass z + mass b = 1)
    (he : mass a + mass b ≤ 2*e)
    (hc : ∀ i j, Game.marginal x a i j = Game.marginal z b i j)
    (m : ∀ y, ∃ U V : J × Fin 4 → F,
      Readout (joinR x a) (joinR z b) U V ∧
      (∀ j, P y j = ∑ k, ‖U (j,k)‖^2) ∧ (∀ j, Q y j = ∑ k, ‖V (j,k)‖^2)) :
    Physical e P Q := by
  have each (y : Y) : ∃ T : J → State (Fin 3) Unit,
      (∀ j, (T j).PosSemidef) ∧ (∑ j, T j) = 1 ∧
      (∀ j, P y j = (joint x a * T j).trace.re) ∧ (∀ j, Q y j = (joint z b * T j).trace.re) := by
    obtain ⟨U,V,hout,hp,hq⟩ := m y
    have nj : Nonempty J := by
      by_contra! empty
      have hh := hout.xx.mass_eq
      rw [mass_join,hx] at hh
      simp [mass] at hh
    obtain ⟨j₀⟩ := nj
    obtain ⟨R,hr,hr1,hu,hv⟩ := effects hout j₀
    exact ⟨R,hr,hr1,fun j => (hp j).trans (hu j).symm,fun j => (hq j).trans (hv j).symm⟩
  choose T ht ht1 hp hq using each
  have tx : (joint x a).trace = 1 := by
    rw [joint,rho_trace,mass_join,hx,Complex.ofReal_one]
  have tz : (joint z b).trace = 1 := by
    rw [joint,rho_trace,mass_join,hz,Complex.ofReal_one]
  have eq : prior (joint x a) = prior (joint z b) := by
    rw [prior_finite,prior_finite,marg_joint,marg_joint]
    ext i j
    rw [Game.marginalMat_apply,Game.marginalMat_apply,hc]
  have hcost : cost (joint x a) (fun _ => 1) + cost (joint z b) (fun _ => 1) ≤ 2*e := by
    rwa [cost_joint,cost_joint,unit_energy,unit_energy]
  refine ⟨Fin 3,Unit,inferInstance,inferInstance,joint x a,joint z b,T,
    ⟨rho_psd _,(normal_finite (rho_psd _) tx).total,
     rho_psd _,(normal_finite (rho_psd _) tz).total,eq,?_⟩,ht,ht1,
    fun y j => (hp y j).trans (chance_finite _ _).symm,
    fun y j => (hq y j).trans (chance_finite _ _).symm⟩
  simpa only [tsum_fintype,cost,one_mul] using hcost

end Asym

/-- A single pair of inputs works for every setting in the family. -/
theorem sufficient {Y J : Type} [Fintype J] {e : ℝ} {P Q : Y → J → ℝ}
    (he : 0 ≤ e) (hc : e ≤ Real.sqrt 2 - 1) (h : Common e P Q) :
    Physical e P Q := by
  obtain ⟨r,t,ht,hre,hfit⟩ := h
  obtain ⟨a,b,c,d,hab,hcd,hac,hdb,heq,hcross⟩ := Asym.rows ht hre
  have hr := le_trans (abs_nonneg t) ht
  have he' : e < 1/2 := hc.trans_lt threeLimit_bounds.2
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  let u := Real.sqrt (r-t)
  let v := Real.sqrt (r+t)
  let s := Real.sqrt (1-e-r)
  have hu' : u^2 = r-t := Real.sq_sqrt (by linarith)
  have hv' : v^2 = r+t := Real.sq_sqrt (by linarith)
  have hs : s^2 = 1-e-r := Real.sq_sqrt (by linarith)
  refine Asym.lift (vac0 u s) (vac1 v s) (exc a b) (exc (-c) (-d)) ?_ ?_ ?_ ?_ ?_
  · simp [mass,vac0,exc,Fintype.sum_prod_type,Fin.sum_univ_three,norm_amp]
    linarith
  · simp [mass,vac1,exc,Fintype.sum_prod_type,Fin.sum_univ_three,norm_amp]
    linarith
  · simp [mass,exc,Fintype.sum_prod_type,Fin.sum_univ_three,norm_amp]
    linarith
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Game.marginal,vac0,vac1,exc,inner_amp,Complex.ext_iff,-inner_self_eq_norm_sq_to_K] <;>
      linarith
  · intro y
    exact Asym.output (hfit y) (three_overlap he hc hr hre) hu' hv'
      (by linarith) (by linarith) (by rw [hs,hcross])

end Iarn4
end

/-! ## 05 · Pilot -/

/- Quantum information research review. Lean 4.37.0.
   The existing IARN-001 equal-cap specification is imported via Solution.
   The conditional estimates here are applied in the subsequent sections. -/

/- Real algebra for the upper bound. The active groups are constructed later,
   using the finite minimization and its feasible directions. -/
set_option autoImplicit false
noncomputable section
namespace ReadoutBounds

-- A supporting line at the neutral cut. No compactness or calculus.
theorem support {m d h k w : ℝ}
    (hm : m ≤ 1) (hk : 0 ≤ k) (hw : w ≤ 1)
    (small : |h| ≤ 1-k)
    (base : 2*w = k*(1+w^2))
    (cut : 2*(m-h*d) ≤ k*(1+m^2-d^2)) :
    (1-k*w)*(m-w) ≤ h*d := by
  by_contra! bad
  have pos : 0 ≤ 1-k := (abs_nonneg h).trans small
  have hh : h*d ≤ (1-k)*|d| := by
    calc
      h*d ≤ |h*d| := le_abs_self _
      _ = |h| * |d| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right small (abs_nonneg d)
  have hh' : -(h*d) ≤ (1-k)*|d| := by
    calc
      -(h*d) ≤ |h*d| := neg_le_abs _
      _ = |h| * |d| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right small (abs_nonneg d)
  have main : 2*((1-k*w)*(m-w)-h*d) ≤ k*((m-w)^2-d^2) := by
    linarith only [cut,base]
  have large : |d| < |m-w| := by
    by_contra! c
    have d2 : (m-w)^2 ≤ d^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) c 2
    have aux := mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr d2)
    linarith only [main,bad,aux]
  rcases le_total m w with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at large
    have aux := mul_le_mul_of_nonneg_left large.le pos
    have aux' := mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hw)) (sub_nonneg.mpr hle)
    linarith only [hh',aux,aux',bad]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at large
    have hh₁ := hh.trans (mul_le_mul_of_nonneg_left large.le pos)
    have aux' : 0 < k := by
      by_contra! h0
      have az := le_antisymm h0 hk
      rw [az] at main bad
      linarith
    have b : 0 < (2-m-w)*(m-w) + d^2 := by
      have l := lt_of_le_of_lt (abs_nonneg d) large
      have v : 0 < 2-m-w := by linarith
      exact add_pos_of_pos_of_nonneg (mul_pos v l) (sq_nonneg _)
    linarith only [cut,base,hh₁,mul_pos aux' b]

-- The exact rationalized convexity comparison behind the two tight groups.
theorem curvature {a m A M : ℝ} (ha : A^2 = 1+(1-a)^2)
    (hm : M^2 = 1+(1-m)^2) :
    (A*M-(1+(1-a)*(1-m))) * (A*M+(1+(1-a)*(1-m))) = (a-m)^2 := by
  linear_combination M^2 * ha + (1+(1-a)^2) * hm

-- It is enough to control the two sides of the optimum simultaneously.
theorem balance {a b x W : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ W)
    (width : a+b ≤ W*(1-x^2)) : 4*x*a ≤ W ∨ 4*b ≤ W := by
  by_contra! bad
  have h := mul_le_mul_of_nonneg_left width hx
  have p := mul_nonneg (mul_nonneg hw (show 0 ≤ 1+x by linarith)) (sq_nonneg (2*x-1))
  linarith only [h,p,bad.1,mul_lt_mul_of_pos_left bad.2 (show 0 < x by
    by_contra! k
    have az := le_antisymm k hx
    rw [az] at bad
    linarith [bad.1])]

theorem scalar {a b x e w g dl dh W : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (he : 0 ≤ e) (hw : 0 ≤ w) (hg : 0 ≤ g) (hW : 0 ≤ W)
    (width : a+b ≤ W*(1-x^2))
    (costL : 1-w^2 ≤ 2*w*x^2*dl) (costH : 1-w^2 ≤ 2*w*dh)
    (low : 2*g*dl ≤ e*a^2) (high : 2*g*dh ≤ e*b^2) :
    16*g*(1-w^2) ≤ e*w*W^2 := by
  rcases balance hx hW width with h | h
  · have hsq := pow_le_pow_left₀ (by positivity) h 2
    calc
      _ ≤ 16*g*(2*w*x^2*dl) := mul_le_mul_of_nonneg_left costL (by positivity)
      _ = (16*w*x^2)*(2*g*dl) := by ring
      _ ≤ (16*w*x^2)*(e*a^2) := mul_le_mul_of_nonneg_left low (by positivity)
      _ = e*w*(4*x*a)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  · have hsq := pow_le_pow_left₀ (by positivity) h 2
    calc
      _ ≤ 16*g*(2*w*dh) := mul_le_mul_of_nonneg_left costH (by positivity)
      _ = 16*w*(2*g*dh) := by ring
      _ ≤ 16*w*(e*b^2) := mul_le_mul_of_nonneg_left high (by positivity)
      _ = e*w*(4*b)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

structure BalanceData (e w g W : ℝ) : Prop where
  e0 : 0 ≤ e
  w0 : 0 ≤ w
  w1 : w < 1
  g0 : 0 ≤ g
  W0 : 0 ≤ W
  groups : ∃ a b x dl dh : ℝ,
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ x ∧
    a+b ≤ W*(1-x^2) ∧
    1-w^2 ≤ 2*w*x^2*dl ∧ 1-w^2 ≤ 2*w*dh ∧
    2*g*dl ≤ e*a^2 ∧ 2*g*dh ≤ e*b^2

variable {e w g W k δ : ℝ}
theorem combine (h : BalanceData e w g W) :
    16*g*(1-w^2) ≤ e*w*W^2 := by
  obtain ⟨_,_,_,_,_,ha,hb,hx,hw,L,H,l,u⟩ := h.groups
  exact scalar ha hb hx h.e0 h.w0 h.g0 h.W0 hw L H l u

theorem binary (h : BalanceData e w g (w-k/2)) (b : 2*w = k*(1+w^2)) :
    16*g*(1-w^2)*(1+w^2)^2 ≤ e*w^7 := by
  have r : (w-k/2)*(1+w^2) = w^3 := by linarith
  calc
    _ ≤ e*w*(w-k/2)^2*(1+w^2)^2 := mul_le_mul_of_nonneg_right (combine h) (sq_nonneg _)
    _ = e*w*((w-k/2)*(1+w^2))^2 := by ring
    _ = _ := by rw [r]; ring

-- Multiplying out a tangent-polynomial certificate avoids calculus.
theorem poly7 (hw : 0 ≤ w) :
    w^7*(1-w) < 0.000194*16*1.7071*(1+w)*(1+w^2)^3 := by
  apply sub_pos.mp
  have id : 0.000194*16*1.7071*(1+w)*(1+w^2)^3 - w^7*(1-w) =
      0.0000812934421155225306213595328 + 0.0000104031646946749401089312*w +
      (w-0.807)^2*(0.0080115976498765870955328 + 0.027975711044786458992*w +
        0.0814399948044584448*w^2 + 0.1832862020050848*w^3 + 0.3535981635776*w^4 +
        0.6192988384*w^5 + w^6) := by ring
  rw [id]
  positivity

theorem poly3 (hw : 0 ≤ w) :
    w^3*(1-w) < 0.001503*16*1.7071*(1+w)*(1+w^2) := by
  apply sub_pos.mp
  have id : 0.001503*16*1.7071*(1+w)*(1+w^2) - w^3*(1-w) =
      0.0000150602261536028672 + 0.000071293157399296*w +
      (w-0.6652)^2*(0.09274149500032 + 0.3714523408*w + w^2) := by ring
  rw [id]
  positivity

theorem uniform {p t c : ℝ} (hw : 0 ≤ w) (h₁ : w < 1)
    (ht : 0 < t) (hp : 0 ≤ p) (b : 2*w = k*(1+w^2))
    (energy : 1.7071*e ≤ 1-k)
    (h : 16*g*(1-w^2)*t ≤ e*p)
    (cert : p*(1-w) < c*16*1.7071*(1+w)*t*(1+w^2)) : g < c := by
  have z : 0 < 1-w := by linarith
  have z' : 0 < 1-w^2 := by
    rw [show 1-w^2=(1-w)*(1+w) by ring]
    positivity
  have c₁ : 1.7071*e*(1+w^2) ≤ (1-w)^2 := by
    linarith only [mul_le_mul_of_nonneg_right energy (show 0 ≤ 1+w^2 by positivity),b]
  have hi : e*p*(1.7071*(1+w^2)) ≤ p*(1-w)^2 := by
    linarith only [mul_le_mul_of_nonneg_left c₁ hp]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 16*(1-w^2)*t*(1.7071*(1+w^2)) by positivity)
  calc
    _ = 16*g*(1-w^2)*t * (1.7071*(1+w^2)) := by ring
    _ ≤ e*p*(1.7071*(1+w^2)) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ p*(1-w)^2 := hi
    _ = p*(1-w)*(1-w) := by ring
    _ < c*16*1.7071*(1+w)*t*(1+w^2)*(1-w) := mul_lt_mul_of_pos_right cert z
    _ = _ := by ring

theorem uniform_binary (h : BalanceData e w g (w-k/2))
    (b : 2*w = k*(1+w^2)) (energy : 1.7071*e ≤ 1-k) : g < 0.000194 := by
  apply uniform h.w0 h.w1 (show 0 < (1+w^2)^2 by positivity)
    (pow_nonneg h.w0 7) b energy (binary h b)
  convert poly7 h.w0 using 1
  ring

theorem uniform_all (h : BalanceData e w g w)
    (b : 2*w = k*(1+w^2)) (energy : 1.7071*e ≤ 1-k) : g < 0.001503 := by
  apply uniform h.w0 h.w1 (show (0:ℝ) < 1 by norm_num)
    (pow_nonneg h.w0 3) b energy
  · linarith only [combine h]
  · simpa only [mul_one] using poly3 h.w0

-- For n = 1-R the hypotheses below follow from n ≥ 1/√2 and the
-- slope-zero application of the quadratic curvature inequality.
theorem small_k {n : ℝ} (hk : 0 ≤ k) (hn : 1 ≤ 2*n-e*k)
    (hz : 2*k*n ≤ 2*δ+e*k^2) : k ≤ 2*δ := by
  linarith only [hz,mul_le_mul_of_nonneg_left hn hk]

theorem seventh_power (h : BalanceData e w g (w-k/2))
    (b : 2*w = k*(1+w^2)) (he : e ≤ 1/2)
    (hk : k ≤ 2*δ) (hd : δ ≤ 1/4) : g ≤ 6*δ^7 := by
  have hw := h.w0
  have hg := h.g0
  have hwk : w ≤ k := by
    have h₁ := h.w1
    have h₂ : 0 ≤ 1-w^2 := by nlinarith
    have h₃ : 0 ≤ k := nonneg_of_mul_nonneg_left (by linarith only [b,hw] :
      0 ≤ k*(1+w^2)) (by positivity)
    linarith only [b,mul_nonneg h₃ h₂]
  have h₄ : w ≤ 1/2 := by linarith
  have h₅ : 3/4 ≤ 1-w^2 := by nlinarith
  have z : 0 ≤ δ := by linarith
  have r : 12*g ≤ e*w^7 := by
    calc
      _ ≤ 16*g*(1-w^2) := by linarith only [mul_le_mul_of_nonneg_left h₅ hg]
      _ ≤ 16*g*(1-w^2)*(1+w^2)^2 :=
        le_mul_of_one_le_right (by have : 0 ≤ 1-w^2 := by linarith
                                   positivity) (by nlinarith [sq_nonneg (w^2)])
      _ ≤ _ := binary h b
  have h₆ := pow_le_pow_left₀ hw (hwk.trans hk) 7
  linarith only [r,mul_le_mul_of_nonneg_right he (pow_nonneg hw 7), h₆, pow_nonneg z 7]

end ReadoutBounds

end

/- Two neutral groups of binary endpoint cuts. We assume their existence,
   contact identities and the inequality supplied by joint feasibility of
   each pair. We do not assume the slope width, Jensen or curvature bounds. -/
set_option autoImplicit false
noncomputable section
namespace ReadoutBounds

structure Cut (k h : ℝ) where
  m : ℝ
  d : ℝ
  p : ℝ
  D : ℝ
  m1 : m ≤ 1
  p0 : 0 < p
  p1 : p < 1
  D0 : 0 ≤ D
  prod : p = m^2-d^2
  touch : 2*(m-h*d) = k*(1+p)
  osc : 2*D*p = (1-p)*(m+|d|)

structure Point (e R s A k h w : ℝ) : Prop where
  e0 : 0 < e
  R0 : 0 ≤ R
  s0 : 0 < s
  circle : R^2+s^2 = e^2
  contact : 1-e-R-s = k*(1-R)
  grad : (1-A)*s = R
  k0 : 0 < k
  hbound : |h| ≤ 1-k
  w0 : 0 < w
  w1 : w < 1
  base : 2*w = k*(1+w^2)

structure Group (k h : ℝ) where
  l : Cut k h
  r : Cut k h
  t : ℝ
  t0 : 0 < t
  t1 : t < 1
  neutral : t*l.d+(1-t)*r.d = 0

variable {e R s A k h w g : ℝ}
namespace Group
variable (G : Group k h)
def M := G.t*G.l.m+(1-G.t)*G.r.m
def P := G.t*G.l.p+(1-G.t)*G.r.p
def cost := G.t*G.l.D+(1-G.t)*G.r.D
-- x is a feasible common radius for the group, y its circle ordinate.
def Fits (e R s g : ℝ) : Prop :=
  ∃ x y : ℝ, x^2+y^2 = e^2 ∧ g*G.cost+(G.M-1)*(x-R)+s-y ≤ 0

theorem Ppos : 0 < G.P := by
  exact add_pos (mul_pos G.t0 G.l.p0) (mul_pos (sub_pos.mpr G.t1) G.r.p0)

theorem nonneg : 0 ≤ G.cost := by
  exact add_nonneg (mul_nonneg G.t0.le G.l.D0)
    (mul_nonneg (sub_nonneg.mpr G.t1.le) G.r.D0)

theorem mean : 2*G.M = k*(1+G.P) := by
  unfold M P
  linear_combination G.t * G.l.touch + (1-G.t)*G.r.touch + 2*h*G.neutral

theorem upper (C : Point e R s A k h w) : G.M ≤ w := by
  have bound (c : Cut k h) : (1-k*w)*(c.m-w) ≤ h*c.d :=
    support c.m1 C.k0.le C.w1.le C.hbound C.base
      (by rw [c.touch,c.prod]; exact le_of_eq (by ring))
  have h1 : k ≤ 1 := by linarith [C.hbound, abs_nonneg h]
  have hp : 0 < 1-k*w := by nlinarith [C.w0, C.w1]
  apply le_of_mul_le_mul_left _ hp
  unfold M
  linarith only [mul_le_mul_of_nonneg_left (bound G.l) G.t0.le,
    mul_le_mul_of_nonneg_left (bound G.r) (sub_nonneg.mpr G.t1.le),
    congrArg (fun r : ℝ => h*r) G.neutral]

theorem Pmax (C : Point e R s A k h w) : G.P ≤ w^2 := by
  apply le_of_mul_le_mul_left _ C.k0
  linarith only [G.mean,G.upper C,C.base]

theorem tangent (C : Point e R s A k h w) (c : Cut k h) :
    k*(2*G.P-c.p-c.p*G.P^2) ≤ 4*G.P^2*c.D := by
  have hh : |h| ≤ 1 := by linarith [C.hbound,C.k0]
  have h0 : -(h*c.d) ≤ |c.d| := by
    calc
      _ ≤ |h*c.d| := neg_le_abs _
      _ = |h| * |c.d| := abs_mul _ _
      _ ≤ 1*|c.d| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
      _ = _ := one_mul _
  have h1 : k*(1-c.p^2) ≤ 4*c.D*c.p := by
    have ht : k*(1+c.p) ≤ 2*(c.m+|c.d|) := by linarith only [c.touch,h0]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_pos.mpr c.p1).le, c.osc]
  apply le_of_mul_le_mul_left _ c.p0
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg G.P),
    mul_nonneg C.k0.le (sq_nonneg (G.P-c.p))]

theorem cost_floor (C : Point e R s A k h w) :
    w*(1-w^2) ≤ 2*G.P*G.cost := by
  have aux : k*(2*G.P-G.P-G.P*G.P^2) ≤ 4*G.P^2*G.cost := by
    have hl := mul_le_mul_of_nonneg_left (G.tangent C G.l) G.t0.le
    have hr := mul_le_mul_of_nonneg_left (G.tangent C G.r) (sub_nonneg.mpr G.t1.le)
    unfold P cost at *
    linarith only [hl,hr]
  have small : G.P^2 ≤ (w^2)^2 := pow_le_pow_left₀ G.Ppos.le (G.Pmax C) 2
  have h0 : k*(1-G.P^2) ≤ 4*G.P*G.cost := by
    apply le_of_mul_le_mul_left _ G.Ppos
    linarith only [aux]
  have heq : 2*w*(1-w^2) = k*(1-(w^2)^2) := by
    rw [C.base]
    ring
  linarith only [heq, h0, mul_le_mul_of_nonneg_left small C.k0.le]

theorem regret (C : Point e R s A k h w) (hf : G.Fits e R s g) :
    2*g*G.cost ≤ e*(G.M-A)^2 := by
  obtain ⟨x,y,circle,atPair⟩ := hf
  have se : s ≤ e := by nlinarith only [C.circle,C.e0,sq_nonneg R]
  have aux : 2*s*(s-y)-2*R*(x-R)=(s-y)^2+(x-R)^2 := by
    linarith only [C.circle,circle]
  have comb : 2*s*g*G.cost + 2*s*(G.M-A)*(x-R) + (s-y)^2+(x-R)^2 ≤ 0 := by
    linarith only [mul_nonpos_of_nonneg_of_nonpos C.s0.le atPair,aux,
      congrArg (fun v : ℝ => v*(x-R)) C.grad]
  have h0 : 2*g*G.cost ≤ s*(G.M-A)^2 := by
    apply le_of_mul_le_mul_left _ C.s0
    linarith only [comb, sq_nonneg (s-y), sq_nonneg (s*(G.M-A)+(x-R))]
  exact h0.trans (mul_le_mul_of_nonneg_right se (sq_nonneg _))
end Group
-- From two neutral contacts bracketing the stationary slope to the scalar proof.
variable (L H : Group k h)
theorem groups_to_balance (C : Point e R s A k h w)
    (hg : 0 ≤ g) (lo : L.M ≤ A) (hi : A ≤ H.M)
    (fl : L.Fits e R s g) (fh : H.Fits e R s g) :
    BalanceData e w g (w-k/2) := by
  have kl := C.k0
  have wl := C.w0
  have W0 : 0 ≤ w-k/2 := by linarith only [C.base, mul_nonneg kl.le (sq_nonneg w)]
  let x : ℝ := Real.sqrt L.P / w
  have xs : x^2*w^2 = L.P := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt L.Ppos.le]
    field_simp
  refine ⟨C.e0.le,wl.le,C.w1,hg,W0, A-L.M,H.M-A,x,L.cost,H.cost,
    sub_nonneg.mpr lo, sub_nonneg.mpr hi, div_nonneg (Real.sqrt_nonneg _) wl.le,?_,?_,?_,?_,?_⟩
  · have id : L.M = k/2+x^2*(w-k/2) := by
      linarith only [L.mean, congrArg (fun v : ℝ => v*x^2) C.base,
        congrArg (fun v : ℝ => k*v) xs]
    linarith only [id,H.upper C]
  · apply le_of_mul_le_mul_left _ wl
    linarith only [L.cost_floor C,congrArg (fun v : ℝ => v*L.cost) xs]
  · apply le_of_mul_le_mul_left _ wl
    linarith only [H.cost_floor C,mul_le_mul_of_nonneg_right (H.Pmax C) H.nonneg]
  · rw [show (A-L.M)^2=(L.M-A)^2 by ring]
    exact L.regret C fl
  · exact H.regret C fh

theorem Group.positive (G : Group k h) (C : Point e R s A k h w) : 0 < G.M := by
  have := mul_pos C.k0 (add_pos zero_lt_one G.Ppos)
  linarith only [this,G.mean]

theorem point_energy (C : Point e R s A k h w) (ha : 0 ≤ A) :
    1.7071*e ≤ 1-k := by
  have le : R ≤ s := by linarith only [C.grad,mul_nonneg ha C.s0.le]
  have c : R^2 ≤ s^2 := pow_le_pow_left₀ C.R0 le 2
  have low : 0.7071*e ≤ s := by nlinarith only [C.s0,c,C.circle,sq_nonneg e]
  have aux : 0 ≤ 1-k := le_trans (abs_nonneg h) C.hbound
  linarith only [low,C.contact,mul_nonneg C.R0 aux]

theorem circle_deficit (C : Point e R s A k h w) (ha : 0 ≤ A) (hb : A ≤ w)
    (hd : 0 ≤ 1-(1+Real.sqrt 2)*e) :
    k ≤ 2*(1-(1+Real.sqrt 2)*e) := by
  have h1 : k ≤ 1 := by linarith only [C.hbound, abs_nonneg h]
  have hk : w ≤ k := by
    have := pow_le_pow_left₀ C.w0.le C.w1.le 2
    nlinarith only [C.base,mul_le_mul_of_nonneg_left this C.k0.le]
  let x := Real.sqrt 2 * e / 2
  have xx : x^2+x^2=e^2 := by
    dsimp [x]
    linear_combination (e^2/2)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have eas : s ≤ e := by nlinarith only [C.circle,C.e0,sq_nonneg R]
  have sr : R ≤ s := by linarith only [C.grad,mul_nonneg ha C.s0.le]
  have xr : R ≤ x := by
    have hz : 0 ≤ x := by dsimp [x]; have := C.e0; positivity
    nlinarith only [hz,xx,C.circle,pow_le_pow_left₀ C.R0 sr 2,C.R0]
  have hn : 1 ≤ 2*(1-R)-e*k := by
    dsimp [x] at xr
    linarith only [hd,xr,mul_le_mul_of_nonneg_left h1 C.e0.le]
  have tangent : 2*(2*x-R-s) ≤ s*A^2 := by
    apply le_of_mul_le_mul_left _ C.s0
    linarith only [C.circle,xx,congrArg (fun v : ℝ => v*(x-R)) C.grad,
      sq_nonneg (s*A-(x-R)),sq_nonneg (s-x)]
  have z := mul_le_mul eas (pow_le_pow_left₀ ha (hb.trans hk) 2)
    (sq_nonneg A) C.e0.le
  apply small_k C.k0.le hn
  dsimp [x] at tangent
  linarith only [C.contact,tangent,z]

-- Headline pilot statement. The two groups come from the active-cut argument,
-- which remains outside Lean. No numerical lower construction is assumed.
theorem consequences (C : Point e R s A k h w) (hg : 0 ≤ g)
    (lo : L.M ≤ A) (hi : A ≤ H.M) (fl : L.Fits e R s g) (fh : H.Fits e R s g) :
    g < 0.000194 ∧
    (0 ≤ 1-(1+Real.sqrt 2)*e → 1-(1+Real.sqrt 2)*e ≤ 1/4 →
      g ≤ 6*(1-(1+Real.sqrt 2)*e)^7) := by
  have hA := (L.positive C).le.trans lo
  have hb := groups_to_balance L H C hg lo hi fl fh
  refine ⟨uniform_binary hb C.base (point_energy C hA), ?_⟩
  intro hd hd'
  have ev : e ≤ 1/2 := by
    have h2 : (1:ℝ) ≤ Real.sqrt 2 := by
      nlinarith only [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [hd,mul_le_mul_of_nonneg_right h2 C.e0.le]
  exact seventh_power hb C.base ev (circle_deficit C hA (hi.trans (H.upper C)) hd) hd'

end ReadoutBounds


end

/- Lean pilot. The cost constraint in EnergyBit.attainable is a separate
   bound for each sign. The mean cap is not inferred from those assumptions. -/
set_option autoImplicit false
noncomputable section
namespace ReadoutBridge
open Real

theorem atom {p q P Q u v z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpP : p ≤ P) (hqQ : q ≤ Q)
    (hz : 0 < z) (hu : u ≤ z) (hv : v*z ≤ 1) :
    2*√(p*q)+(P-p)*u+(Q-q)*v ≤ P*z+Q/z := by
  have hh : 2*√(p*q)*z ≤ p*z^2+q := by
    rw [Real.sqrt_mul hp]
    calc
      _ ≤ (√p)^2*z^2+(√q)^2 := by nlinarith only [sq_nonneg (√p*z-√q)]
      _ = _ := by rw [Real.sq_sqrt hp, Real.sq_sqrt hq]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hpP)) hz.le
  have h₂ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hqQ)
  rw [← sub_le_iff_le_add', le_div_iff₀ hz]
  linarith only [hh, h₁, h₂]

variable {J Y : Type} [Fintype J]

-- This implication accepts unequal residual masses.
theorem endpoint {P Q p q z : J → ℝ} {a b u v f : ℝ}
    (hP : ∑ i, P i = 1) (hQ : ∑ i, Q i = 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ P i) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ Q i)
    (ha : ∑ i, p i = a) (hb : ∑ i, q i = b) (hf : f ≤ ∑ i, √(p i*q i))
    (hz : ∀ i, 0 < z i ∧ u ≤ z i ∧ v*z i ≤ 1) :
    2*f+(1-a)*u+(1-b)*v ≤ ∑ i, (P i*z i+Q i/z i) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    atom (hp i).1 (hq i).1 (hp i).2 (hq i).2 (hz i).1 (hz i).2.1 (hz i).2.2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, hP, hQ, ha, hb] at h
  linarith only [hf,h]

-- The old quantum theorem supplies one common r before y and all scores.
theorem source_cut {e : ℝ} {P Q : Y → J → ℝ} (he : 0 ≤ e) (hc : e ≤ √2-1)
    (h : EnergyBit.attainable e P Q) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ e ∧ ∀ (y : Y) (u v : ℝ) (z : J → ℝ),
      (∀ i, 0 < z i ∧ u ≤ z i ∧ v*z i ≤ 1) →
      2*(1-e-r-√(e^2-r^2))+r*u+r*v ≤ ∑ i, (P y i*z i+Q y i/z i) := by
  obtain ⟨r,h₀,h₁,hr⟩ := (EnergyBit.criterion he hc).mp h
  refine ⟨r,h₀,h₁,?_⟩
  intro y u v z hz
  obtain ⟨_,_,hP,hQ,p,q,hp,hq,ha,hb,hf⟩ := hr y
  have ht := endpoint hP hQ hp hq ha hb hf hz
  rw [show 1-(1-r)=r by ring] at ht
  exact ht

-- The existing probability retention proof does not need equal deletions.
theorem unbalanced_column {P Q : J → ℝ} {r t s c : ℝ}
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hs : 0 ≤ s) (ht : |t| ≤ r) (hc : 0 ≤ c)
    (h₁ : s+(r-t) ≤ ∑ i, P i) (h₂ : s+(r+t) ≤ ∑ i, Q i)
    (hf : √(s*(s+2*r))-c ≤ ∑ i, √(P i*Q i)) :
    ∃ p q : J → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ P i) ∧ (∀ i, 0 ≤ q i ∧ q i ≤ Q i) ∧
      (∑ i, p i) = (∑ i, P i)-(r-t) ∧ (∑ i, q i) = (∑ i, Q i)-(r+t) ∧
      s-c ≤ ∑ i, √(p i*q i) := by
  obtain ⟨lo,hi⟩ := abs_le.mp ht
  apply Light.retain P Q hP hQ s (r-t) (r+t) c hs (by linarith) (by linarith) hc h₁ h₂
  rw [show s+(r-t)+(r+t)=s+2*r by ring]
  exact hf
end ReadoutBridge
end
/- Formal pilot in the retained-law model. B is indexed with the inputs
   exchanged in both its laws and its scores, hence its parameter is -t. -/
set_option autoImplicit false
noncomputable section
namespace Triple
open Real
abbrev V := Fin 3 → ℝ
abbrev Rows := V × V
def code (p q K : ℝ) : Rows := (![1-p-K,p,K], ![q,1-q-K,K])
def law (P : V) := (∀ j, 0 ≤ P j) ∧ ∑ j, P j = 1
def admits (e r t : ℝ) (X : Rows) : Prop :=
  law X.1 ∧ law X.2 ∧ ∃ p q : V,
    (∀ i, 0 ≤ p i ∧ p i ≤ X.1 i) ∧ (∀ i, 0 ≤ q i ∧ q i ≤ X.2 i) ∧
    (∑ i, p i) = 1-r+t ∧ (∑ i, q i) = 1-r-t ∧
    1-e-r-√(e^2-r^2) ≤ ∑ i, √(p i*q i)
def allowed (e r t : ℝ) := |t| ≤ r ∧ r ≤ e
def allFit (e : ℝ) (X Y Z : Rows) :=
  ∃ r t, allowed e r t ∧ admits e r t X ∧ admits e r (-t) Y ∧ admits e r t Z
def score (S X : Rows) : ℝ := (∑ i, (S.1 i * X.1 i + S.2 i * X.2 i))/2
def bounded (S : Rows) := (∀ i, |S.1 i| ≤ 1) ∧ (∀ i, |S.2 i| ≤ 1)
def value (a b c : ℝ) (S T U X Y Z : Rows) :=
  a*score S X + b*score T Y + c*score U Z
def valid (a b c : ℝ) (S T U : Rows) :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c = 1 ∧ bounded S ∧ bounded T ∧ bounded U

theorem exact_point {e r t p q K i j l : ℝ} (ht : |t| ≤ r)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hK : 0 ≤ K) (h₀ : 0 ≤ 1-r+t-p-K)
    (h₁ : 0 ≤ 1-r-t-q-K)
    (hi : i^2 ≤ (1-r+t-p-K)*q) (hj : j^2 ≤ p*(1-r-t-q-K))
    (hl : l^2 ≤ e^2-r^2) (sum : 1-e-r ≤ i+j+K+l) :
    admits e r t (code p q K) := by
  obtain ⟨ta,tb⟩ := abs_le.mp ht
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,![1-r+t-p-K,p,K],![q,1-r-t-q-K,K],?_,?_,?_,?_,?_⟩
  · intro a
    fin_cases a <;> simp [code] <;> linarith
  · simp [code,Fin.sum_univ_succ]
  · intro a
    fin_cases a <;> simp [code] <;> linarith
  · simp [code,Fin.sum_univ_succ]
  · intro a
    fin_cases a <;> simp [code] <;> first | linarith | (constructor <;> linarith)
  · intro a
    fin_cases a <;> simp [code] <;> first | linarith | (constructor <;> linarith)
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
  · have rt {x y : ℝ} (h : x^2 ≤ y) : x ≤ √y :=
      (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt h))
    simp [Fin.sum_univ_succ]
    have kk := rt (x := K) (y := K*K) (by nlinarith)
    linarith only [kk, rt hi,rt hj,rt hl,sum]

def scores (u v D : ℝ) (z : V) : Rows :=
  (fun i => 1-(z i-u)/D, fun i => 1-(1/z i-v)/D)

theorem floor {e r t u v D : ℝ} {X : Rows} {z : V}
    (h : admits e r t X) (hd : 0 < D)
    (hz : ∀ i, 0 < z i ∧ u ≤ z i ∧ v*z i ≤ 1) :
    2*D*score (scores u v D z) X + (2*(1-e-r-√(e^2-r^2))+ (r-t)*u+(r+t)*v)
       ≤ 2*D+u+v := by
  obtain ⟨⟨_,P⟩,⟨_,Q⟩,p,q,hp,hq,a,b,c⟩ := h
  have h1 := ReadoutBridge.endpoint P Q hp hq a b c hz
  have eq : 2*D*score (scores u v D z) X + ∑ i, (X.1 i*z i+X.2 i/z i) =
      (D+u)*(∑ i, X.1 i)+(D+v)*(∑ i, X.2 i) := by
    unfold score
    rw [show ∀ x : ℝ, 2*D*(x/2)=D*x from fun x => by ring]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [scores]
    have hu := (hz i).1
    field_simp
    ring
  rw [P,Q] at eq
  linarith only [eq,h1]

theorem row_bound {p q K i j g : ℝ} {S : Rows} (h : bounded S)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (he : i+j=g) :
    score S (code (p-i) (q-j) K) - score S (code p q K) ≤ g := by
  have h0 : S.1 0 - S.1 1 ≤ 2 := by
    linarith [(abs_le.mp (h.1 0)).2,(abs_le.mp (h.1 1)).1]
  have h1 : S.2 1 - S.2 0 ≤ 2 := by
    linarith [(abs_le.mp (h.2 1)).2,(abs_le.mp (h.2 0)).1]
  simp [score,code,Fin.sum_univ_succ]
  linarith only [mul_le_mul_of_nonneg_left h0 hi,mul_le_mul_of_nonneg_left h1 hj,he]
end Triple
end
/- Finite exact example, parameterized by the retained-law model.
   B is stored in reflected input order. The binary settings have an
   unused third atom of mass zero. No conditioning on outcomes. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Triple
namespace Exact
open Real

def e : ℝ := 11/200
def g : ℝ := 3/6250
def p : ℝ := 2096413431057/14295606173000
def q : ℝ := 29372205069769/71478030865000
def h : ℝ := 4352051/998905000
def K : ℝ := 409364271/499452500
def A := code (p-g) q 0
def C := code (h-g/2) (h-g/2) K
def A' := code p q 0
def C' := code h h K
def pairs :=
  (∃ r t, allowed e r t ∧ admits e r t A ∧ admits e r (-t) A) ∧
  (∃ r t, allowed e r t ∧ admits e r t A ∧ admits e r t C) ∧
  (∃ r t, allowed e r t ∧ admits e r (-t) A ∧ admits e r t C)

theorem ab : admits e (2023/100000) 0 A := by
  apply exact_point (i:=14631927/25000000) (j:=1441755857/5000000000) (l:=81831/1600000)
  all_goals norm_num [e,p,q,g]

theorem acA : admits e (167/5000) (1/40) A := by
  apply exact_point (i:=5894154043/10000000000) (j:=2785088661/10000000000)
    (l:=218485697/5000000000)
  all_goals norm_num [e,p,q,g]

theorem acC : admits e (167/5000) (1/40) C := by
  apply exact_point (i:=52575201/2000000000) (j:=44054369/2000000000)
    (l:=218485697/5000000000)
  all_goals norm_num [e,h,K,g]

theorem bcC : admits e (167/5000) (-(1/40)) C := by
  apply exact_point (j:=52575201/2000000000) (i:=44054369/2000000000)
    (l:=218485697/5000000000)
  all_goals norm_num [e,h,K,g]

theorem pairwise : pairs := by
  refine ⟨⟨2023/100000,0,?_,ab,by simpa only [neg_zero] using ab⟩,
    ⟨167/5000,1/40,?_,acA,acC⟩,
    ⟨167/5000,-(1/40),?_,by simpa only [neg_neg] using acA,bcC⟩⟩
  all_goals norm_num [allowed,e]

theorem repairA : admits e (3663/145000) 0 A' := by
  apply exact_point (i:=20847955923493/35739015432500) (j:=41106145707/142956061730)
    (l:=1771/36250)
  all_goals norm_num [e,p,q]

theorem repairC : admits e (3663/145000) 0 C' := by
  apply exact_point (i:=256003/9989050) (j:=256003/9989050) (l:=1771/36250)
  all_goals norm_num [e,h,K]

theorem repair : allFit e A' A' C' :=
  ⟨3663/145000,0,by norm_num [allowed,e],repairA,by simpa only [neg_zero] using repairA,repairC⟩

theorem upper {a b c : ℝ} {S T U : Rows} (ok : valid a b c S T U) :
    value a b c S T U A A C - value a b c S T U A' A' C' ≤ g := by
  obtain ⟨a0,b0,c0,sm,s,t,u⟩ := ok
  have ra (V : Rows) (hv : bounded V) : score V A - score V A' ≤ g := by
    simpa only [sub_zero, A, A'] using
      row_bound (p:=p) (q:=q) (K:=0) (g:=g) (i:=g) (j:=0) hv
        (by norm_num [g]) le_rfl (add_zero _)
  have rc : score U C - score U C' ≤ g :=
    row_bound (p:=h) (q:=h) (K:=K) (g:=g) (i:=g/2) (j:=g/2) u
      (by norm_num [g]) (by norm_num [g]) (by ring)
  unfold value
  linarith only [mul_le_mul_of_nonneg_left (ra S s) a0, mul_le_mul_of_nonneg_left (ra T t) b0,
    mul_le_mul_of_nonneg_left rc c0,congrArg (fun v : ℝ => v*g) sm]

def x : ℝ := 5419613/7693522
def y : ℝ := 51/100
def z : ℝ := 17/100
def da : ℝ := 492951937/784739244
def dc : ℝ := 9711/3400
def ma : ℝ := 124174592930300/696895585573843
def mc : ℝ := 448546399713243/696895585573843
def SA := scores x y da ![x,1/y,1]
def SC := scores z z dc ![z,1/z,1]
theorem valid_test : valid ma ma mc SA SA SC := by
  have s : bounded SA := by
    constructor <;> intro i <;> fin_cases i <;> norm_num [SA,scores,x,y,da,abs_le]
  have t : bounded SC := by
    constructor <;> intro i <;> fin_cases i <;> norm_num [SC,scores,z,dc,abs_le]
  exact ⟨by norm_num [ma],by norm_num [ma],by norm_num [mc],by norm_num [ma,mc],s,s,t⟩

theorem target : value ma ma mc SA SA SC A A C = 5952270441286739933/8711194819673037500 := by
  norm_num [value,score,A,C,code,SA,SC,scores,p,q,h,K,x,y,z,da,dc,ma,mc,g,Fin.sum_univ_succ]

theorem circle {r t : ℝ} (hr : allowed e r t) :
    (3663/145000)*r + (1771/36250)*√(e^2-r^2) ≤ e^2 := by
  have r0 := (abs_nonneg t).trans hr.1
  have sq := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ r0 hr.2 2))
  have h1 := sq_nonneg (r-3663/145000)
  have h2 := sq_nonneg (√(e^2-r^2)-1771/36250)
  unfold e at *
  linarith only [sq,h1,h2]

theorem lower {X Y Z : Rows} (fit : allFit e X Y Z) :
    g ≤ value ma ma mc SA SA SC A A C - value ma ma mc SA SA SC X Y Z := by
  obtain ⟨r,t,rt,fX,fY,fZ⟩ := fit
  have az : ∀ i : Fin 3, 0 < ![x,1/y,1] i ∧ x ≤ ![x,1/y,1] i ∧ y*![x,1/y,1] i ≤ 1 := by
    intro i; fin_cases i <;> norm_num [x,y]
  have cz : ∀ i : Fin 3, 0 < ![z,1/z,1] i ∧ z ≤ ![z,1/z,1] i ∧ z*![z,1/z,1] i ≤ 1 := by
    intro i; fin_cases i <;> norm_num [z]
  have hx := Triple.floor fX (show 0 < da by norm_num [da]) az
  have hy := Triple.floor fY (show 0 < da by norm_num [da]) az
  have hz := Triple.floor fZ (show 0 < dc by norm_num [dc]) cz
  have ht := circle rt
  rw [target]
  unfold value SA SC
  unfold ma mc g da dc x y z e at *
  linarith only [hx,hy,hz,ht]

theorem exact_game :
    pairs ∧ ¬allFit e A A C ∧ valid ma ma mc SA SA SC ∧
    (∀ X Y Z, allFit e X Y Z →
      g ≤ value ma ma mc SA SA SC A A C - value ma ma mc SA SA SC X Y Z) ∧
    allFit e A' A' C' ∧ (∀ a b c S T U, valid a b c S T U →
      value a b c S T U A A C - value a b c S T U A' A' C' ≤ g) := by
  refine ⟨pairwise,?_,valid_test,fun _ _ _ ht => lower ht,repair,fun _ _ _ _ _ _ ht => upper ht⟩
  intro f
  have h0 := lower f
  rw [sub_self] at h0
  norm_num [g] at h0

end Exact
end Triple
end

/- IARN-001 at the interface to finite quantum data. For the second setting
   use swapped input labels in the mathematical arrays, then undo that swap. -/
set_option autoImplicit false
noncomputable section
namespace Triple

theorem zero_iff {e r : ℝ} (X : Rows) :
    admits e r 0 X ↔ EnergyBit.retained e r X.1 X.2 := by
  simp only [admits, law, EnergyBit.retained, add_zero, sub_zero]
  constructor
  · rintro ⟨⟨pa,pb⟩,⟨qa,qb⟩,rest⟩
    exact ⟨pa,qa,pb,qb,rest⟩
  · rintro ⟨pa,qa,pb,qb,rest⟩
    exact ⟨⟨pa,pb⟩,⟨qa,qb⟩,rest⟩

theorem exchange {e r : ℝ} (X : Rows) : admits e r 0 X → admits e r 0 (X.2,X.1) := by
  simp only [admits, add_zero, sub_zero]
  rintro ⟨P,Q,p,q,hp,hq,a,b,aff⟩
  refine ⟨Q,P,q,p,hq,hp,b,a,?_⟩
  simpa only [mul_comm] using aff

def equalCaps (e : ℝ) (X Y Z : Rows) :=
  EnergyBit.attainable e ![X.1,Y.2,Z.1] ![X.2,Y.1,Z.2]

theorem equal_characterization {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e ≤ Real.sqrt 2-1) (X Y Z : Rows) :
    equalCaps e X Y Z ↔ ∃ r, 0 ≤ r ∧ r ≤ e ∧ admits e r 0 X ∧ admits e r 0 Y ∧ admits e r 0 Z := by
  unfold equalCaps
  rw [EnergyBit.criterion h₀ h₁]
  constructor
  · rintro ⟨r,hr,hr',h⟩
    have hy := (zero_iff (e:=e) (r:=r) (Y.2,Y.1)).mpr (h 1)
    exact ⟨r,hr,hr',(zero_iff X).mpr (h 0),exchange _ hy,(zero_iff Z).mpr (h 2)⟩
  · rintro ⟨r,hr,hr',p,q,u⟩
    refine ⟨r,hr,hr',?_⟩
    intro j
    fin_cases j
    · exact (zero_iff X).mp p
    · exact (zero_iff (Y.2,Y.1)).mp (exchange _ q)
    · exact (zero_iff Z).mp u

namespace Exact
theorem energy_range : e ≤ Real.sqrt 2-1 := by
  unfold e
  nlinarith only [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem equal_fit {X Y Z : Rows} (fit : equalCaps e X Y Z) : allFit e X Y Z := by
  obtain ⟨r,a,b,p1,p2,p3⟩ :=
    (equal_characterization (by norm_num [e]) energy_range X Y Z).mp fit
  exact ⟨r,0,⟨by simpa using a,b⟩,p1,by simpa only [neg_zero] using p2,p3⟩

theorem equal_physical_game :
    ¬equalCaps e A A C ∧ valid ma ma mc SA SA SC ∧
    (∀ X Y Z, equalCaps e X Y Z →
      g ≤ value ma ma mc SA SA SC A A C - value ma ma mc SA SA SC X Y Z) ∧
    equalCaps e A' A' C' ∧ (∀ a b c S T U, valid a b c S T U →
      value a b c S T U A A C - value a b c S T U A' A' C' ≤ g) := by
  refine ⟨fun ht => exact_game.2.1 (equal_fit ht), valid_test,fun _ _ _ ht => lower (equal_fit ht),
    ?_,fun _ _ _ _ _ _ ht => upper ht⟩
  exact (equal_characterization (by norm_num [e]) energy_range A' A' C').mpr
    ⟨3663/145000,by norm_num,by norm_num [e],repairA,repairA,repairC⟩
end Exact
end Triple
end

/-! ## 06 · Lower -/

/-! IARN-004. Transfer the exact ternary game to the mean-energy model.
At setting 1 both laws and scores use the opposite input order. -/
set_option autoImplicit false
noncomputable section
namespace Iarn4
open Triple Triple.Exact

namespace Ternary

private def first (X Y Z : Triple.Rows) : Fin 3 → V := ![X.1,Y.2,Z.1]
private def second (X Y Z : Triple.Rows) : Fin 3 → V := ![X.2,Y.1,Z.2]

private theorem fits {r t : ℝ} (X : Triple.Rows) : admits e r t X ↔ Fit e r t X.1 X.2 := by
  constructor
  · rintro ⟨⟨hp,sp⟩,⟨hq,sq⟩,h⟩
    exact ⟨hp,hq,sp,sq,h⟩
  · rintro ⟨hp,hq,sp,sq,h⟩
    exact ⟨⟨hp,sp⟩,⟨hq,sq⟩,h⟩

private theorem reverse {r t : ℝ} {P Q : V} (h : Fit e r t P Q) :
    Fit e r (-t) Q P := by
  obtain ⟨hp,hq,sp,sq,p,q,hp',hq',mp,mq,hf⟩ := h
  refine ⟨hq,hp,sq,sp,q,p,hq',hp',?_,?_,?_⟩
  · rw [mq,sub_eq_add_neg (1-r) t]
  · rw [mp,sub_neg_eq_add]
  · simpa only [mul_comm] using hf

private theorem middle {r t : ℝ} (Y : Triple.Rows) : admits e r (-t) Y ↔ Fit e r t Y.2 Y.1 := by
  constructor
  · intro h
    simpa only [neg_neg] using reverse ((fits Y).mp h)
  · intro h
    exact (fits Y).mpr (reverse h)

private theorem realizable {X Y Z : Triple.Rows} (h : allFit e X Y Z) :
    Physical e (first X Y Z) (second X Y Z) := by
  obtain ⟨r,t,⟨hr,he⟩,p,q,u⟩ := h
  refine sufficient (by norm_num [e]) energy_range ⟨r,t,hr,he,?_⟩
  intro i
  fin_cases i
  · exact (fits X).mp p
  · exact (middle Y).mp q
  · exact (fits Z).mp u

private theorem feasible {P Q : Fin 3 → V} (h : Physical e P Q) :
    allFit e (P 0,Q 0) (Q 1,P 1) (P 2,Q 2) := by
  obtain ⟨r,t,hr,he,f⟩ := necessary_all h
  exact ⟨r,t,⟨hr,he⟩,(fits _).mpr (f 0),(middle _).mpr (f 1),(fits _).mpr (f 2)⟩

/-- A possibly different radius and imbalance is available for each pair. -/
private theorem two (h : pairs) : Two e (first A A C) (second A A C) := by
  obtain ⟨⟨r,t,⟨r₁,r₂⟩,a,b⟩,⟨s,u,⟨s₁,s₂⟩,a',c⟩,⟨v,w,⟨v₁,v₂⟩,b',c'⟩⟩ := h
  have pairsFit (i j : Fin 3) : ∃ R T, |T| ≤ R ∧ R ≤ e ∧
      Fit e R T (first A A C i) (second A A C i) ∧
      Fit e R T (first A A C j) (second A A C j) := by
    fin_cases i <;> fin_cases j
    · exact ⟨r,t,r₁,r₂,(fits A).mp a,(fits A).mp a⟩
    · exact ⟨r,t,r₁,r₂,(fits A).mp a,(middle A).mp b⟩
    · exact ⟨s,u,s₁,s₂,(fits A).mp a',(fits C).mp c⟩
    · exact ⟨r,t,r₁,r₂,(middle A).mp b,(fits A).mp a⟩
    · exact ⟨r,t,r₁,r₂,(middle A).mp b,(middle A).mp b⟩
    · exact ⟨v,w,v₁,v₂,(middle A).mp b',(fits C).mp c'⟩
    · exact ⟨s,u,s₁,s₂,(fits C).mp c,(fits A).mp a'⟩
    · exact ⟨v,w,v₁,v₂,(fits C).mp c',(middle A).mp b'⟩
    · exact ⟨s,u,s₁,s₂,(fits C).mp c,(fits C).mp c⟩
  intro i j
  obtain ⟨R,T,hR,hE,p,q⟩ := pairsFit i j
  refine sufficient (by norm_num [e]) energy_range ⟨R,T,hR,hE,?_⟩
  rintro (_|_)
  · exact q
  · exact p

private theorem valid_test_rows {a b c : ℝ} {S T U : Triple.Rows} (h : valid a b c S T U) :
    Valid ![a,b,c] (first S T U) (second S T U) := by
  obtain ⟨ha,hb,hc,hs,p,q,u⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · rw [Fin.sum_univ_three]
    exact hs
  · intro i
    fin_cases i
    · exact p.1
    · exact q.2
    · exact u.1
  · intro i
    fin_cases i
    · exact p.2
    · exact q.1
    · exact u.2

private theorem valid_rows {w : V} {S T : Fin 3 → V} (h : Valid w S T) :
    valid (w 0) (w 1) (w 2) (S 0,T 0) (T 1,S 1) (S 2,T 2) := by
  obtain ⟨hw,hs,s,t⟩ := h
  rw [Fin.sum_univ_three] at hs
  exact ⟨hw 0,hw 1,hw 2,hs,⟨s 0,t 0⟩,⟨t 1,s 1⟩,⟨s 2,t 2⟩⟩

private theorem pay_eq (w : V) (S T P Q : Fin 3 → V) :
    Pay w S T P Q = value (w 0) (w 1) (w 2) (S 0,T 0) (T 1,S 1) (S 2,T 2)
      (P 0,Q 0) (Q 1,P 1) (P 2,Q 2) := by
  have mid : (∑ j, (S 1 j * P 1 j + T 1 j * Q 1 j)) =
      ∑ j, (T 1 j * Q 1 j + S 1 j * P 1 j) :=
    Finset.sum_congr rfl fun _ _ => add_comm _ _
  unfold Pay
  rw [Fin.sum_univ_three,mid]
  rfl

end Ternary

open Ternary

/-- A ternary family passes all two-setting tests. A single valid game
certifies the loss against every physical family, and a single physical
repair attains that bound against every valid game. -/
theorem ternary_gap : TernaryGap := by
  obtain ⟨pairsOk,_,testOk,lo,repairOk,hi⟩ := exact_game
  refine ⟨first A A C,second A A C,two pairsOk,?_,
    ⟨![ma,ma,mc],first SA SA SC,second SA SA SC,valid_test_rows testOk,?_⟩,
    ⟨first A' A' C',second A' A' C',realizable repairOk,?_⟩⟩
  · refine ⟨rfl,rfl,rfl,rfl,?_⟩
    intro j
    fin_cases j <;> norm_num [first,second,C,Triple.code,h,g,K]
  · intro P Q h
    rw [pay_eq,pay_eq]
    exact lo _ _ _ (feasible h)
  · intro w S T h
    rw [pay_eq,pay_eq]
    exact hi _ _ _ _ _ _ (valid_rows h)

end Iarn4
end

/-! ## 07 · Upper -/

/-!
# From binary error pairs to bounded games

Choose the outcome order once per setting and keep it fixed across all
two-setting tests. After applying the scalar bound, undo this permutation
before comparing scores against the original payoff tables.
-/

set_option autoImplicit false
noncomputable section
namespace Iarn4

namespace Upper
variable {Y J : Type} [Fintype J] {e r t : ℝ}

private theorem pair_fit {P Q : Y → J → ℝ} (h : Two e P Q) (i j : Y) :
    ∃ r t, |t| ≤ r ∧ r ≤ e ∧ Fit e r t (P i) (Q i) ∧ Fit e r t (P j) (Q j) := by
  obtain ⟨r,t,ht,hr,hf⟩ := necessary_all (h i j)
  exact ⟨r,t,ht,hr,hf true,hf false⟩

private theorem laws {P Q : Y → J → ℝ} (h : Two e P Q) (i : Y) :
    (∀ j, 0 ≤ P i j) ∧ (∀ j, 0 ≤ Q i j) ∧ (∑ j, P i j) = 1 ∧ (∑ j, Q i j) = 1 := by
  obtain ⟨_,_,_,_,⟨hp,hq,hp1,hq1,_⟩,_⟩ := pair_fit h i i
  exact ⟨hp,hq,hp1,hq1⟩

private theorem zero {P Q : Y → J → ℝ} (hc : 0 ≤ Real.sqrt 2 - 1) (h : Two 0 P Q) :
    Physical 0 P Q := by
  apply sufficient le_rfl hc
  refine ⟨0,0,by simp,le_rfl,?_⟩
  intro i
  obtain ⟨r,t,ht,hr,hf,_⟩ := pair_fit h i i
  have eqr : r = 0 := le_antisymm hr ((abs_nonneg t).trans ht)
  have eqt : t = 0 := abs_nonpos_iff.mp (ht.trans hr)
  rwa [eqr,eqt] at hf

private theorem above {P Q : Y → J → ℝ} (hc : Real.sqrt 2 - 1 ≤ e) (h : Two e P Q) :
    Physical e P Q := by
  obtain ⟨B,S,b,s,X,Z,T,⟨hx,tx,hz,tz,hm,cx,cz⟩,ht,hs,hp,hq⟩ :=
    (EnergyBit.all_laws (P := P) (Q := Q) hc).mpr (laws h)
  exact ⟨B,S,b,s,X,Z,T,⟨hx,tx,hz,tz,hm,by linarith only [cx,cz]⟩,ht,hs,hp,hq⟩

private theorem reindex (σ : Equiv.Perm J) {P Q : J → ℝ} (h : Fit e r t P Q) :
    Fit e r t (fun j => P (σ j)) (fun j => Q (σ j)) := by
  obtain ⟨hp,hq,hp1,hq1,f,g,hf,hg,mf,mg,ha⟩ := h
  exact ⟨fun j => hp (σ j),fun j => hq (σ j),(Equiv.sum_comp σ P).trans hp1,
    (Equiv.sum_comp σ Q).trans hq1,fun j => f (σ j),fun j => g (σ j),
    fun j => hf (σ j),fun j => hg (σ j),
    (Equiv.sum_comp σ f).trans mf,(Equiv.sum_comp σ g).trans mg,
    ha.trans_eq (Equiv.sum_comp σ (fun j => Real.sqrt (f j*g j))).symm⟩

/-- The outcome more likely under the first preparation is labelled zero. -/
private theorem orient (P Q : Fin 2 → ℝ)
    (h : (∀ j, 0 ≤ P j) ∧ (∀ j, 0 ≤ Q j) ∧ (∑ j, P j) = 1 ∧ (∑ j, Q j) = 1) :
    ∃ (σ : Equiv.Perm (Fin 2)) (p q : ℝ), 0 ≤ p ∧ 0 ≤ q ∧ p+q ≤ 1 ∧
      (fun j => P (σ j)) = ![1-p,p] ∧ (fun j => Q (σ j)) = ![q,1-q] := by
  obtain ⟨hp,hq,hp1,hq1⟩ := h
  rw [Fin.sum_univ_two] at hp1 hq1
  by_cases hle : P 1 + Q 0 ≤ 1
  · refine ⟨Equiv.refl _,P 1,Q 0,hp 1,hq 0,hle,?_,?_⟩
    · funext j
      fin_cases j
      · change P 0 = 1-P 1
        linarith only [hp1]
      · rfl
    · funext j
      fin_cases j
      · rfl
      · change Q 1 = 1-Q 0
        linarith only [hq1]
  · refine ⟨Equiv.swap 0 1,P 0,Q 1,hp 0,hq 1,by linarith only [hp1,hq1,hle],?_,?_⟩
    · funext j
      fin_cases j
      · change P (Equiv.swap 0 1 0) = 1-P 0
        rw [Equiv.swap_apply_left]
        linarith only [hp1]
      · change P (Equiv.swap 0 1 1) = P 0
        rw [Equiv.swap_apply_right]
    · funext j
      fin_cases j
      · change Q (Equiv.swap 0 1 0) = Q 1
        rw [Equiv.swap_apply_left]
      · change Q (Equiv.swap 0 1 1) = 1-Q 1
        rw [Equiv.swap_apply_right]
        linarith only [hq1]

private def score (S T P Q : Fin 2 → ℝ) :=
  (∑ j, (S j * P j + T j * Q j))/2

private theorem score_perm (σ : Equiv.Perm (Fin 2)) (S T P Q : Fin 2 → ℝ) :
    score S T P Q = score (fun j => S (σ j)) (fun j => T (σ j))
      (fun j => P (σ j)) (fun j => Q (σ j)) :=
  congrArg (fun x : ℝ => x/2) (Equiv.sum_comp σ (fun j => S j * P j + T j * Q j)).symm

/-- Each change in error moves the same mass between two bins. The
payoff difference across the bins is bounded by two. -/
private theorem score_loss {p q u v : ℝ} {S T : Fin 2 → ℝ}
    (hs : ∀ j, |S j| ≤ 1) (ht : ∀ j, |T j| ≤ 1) (hp : p ≤ u) (hq : q ≤ v) :
    score S T ![1-p,p] ![q,1-q] - score S T ![1-u,u] ![v,1-v] ≤ u-p+(v-q) := by
  have hS : S 0 - S 1 ≤ 2 := by
    linarith only [(abs_le.mp (hs 0)).2,(abs_le.mp (hs 1)).1]
  have hT : T 1 - T 0 ≤ 2 := by
    linarith only [(abs_le.mp (ht 1)).2,(abs_le.mp (ht 0)).1]
  simp only [score,Fin.sum_univ_two]
  change (S 0*(1-p) + T 0*q + (S 1*p + T 1*(1-q)))/2 -
    (S 0*(1-u) + T 0*v + (S 1*u + T 1*(1-v)))/2 ≤ _
  linarith only [mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr hp),
    mul_le_mul_of_nonneg_right hT (sub_nonneg.mpr hq)]

variable [Fintype Y] {P Q : Y → Fin 2 → ℝ}

private theorem exact_game (h : Physical e P Q) :
    ∃ U V, Physical e U V ∧
      ∀ w S T, Valid w S T → Pay w S T P Q - Pay w S T U V < 0.000194 := by
  refine ⟨P,Q,h,?_⟩
  intro w S T _
  rw [sub_self]
  norm_num

private theorem interior (core : BinaryCore) (he : 0 < e) (hc : e < Real.sqrt 2 - 1)
    (h : Two e P Q) :
    ∃ U V, Physical e U V ∧
      ∀ w S T, Valid w S T → Pay w S T P Q - Pay w S T U V < 0.000194 := by
  classical
  choose σ p q hp hq hsum hP hQ using fun i => orient (P i) (Q i) (laws h i)
  have bin {r t : ℝ} (i : Y) (hf : Fit e r t (P i) (Q i)) : Bin e r t (p i) (q i) := by
    have h' := reindex (σ i) hf
    rw [hP i,hQ i] at h'
    exact h'
  have pairs (i j : Y) :
      ∃ r t, |t| ≤ r ∧ r ≤ e ∧ Bin e r t (p i) (q i) ∧ Bin e r t (p j) (q j) := by
    obtain ⟨r,t,ht,hr,hi,hj⟩ := pair_fit h i j
    exact ⟨r,t,ht,hr,bin i hi,bin j hj⟩
  obtain ⟨r,t,g,u,v,ht,hr,hg,hout⟩ :=
    core he hc p q (fun i => ⟨hp i,hq i,hsum i⟩) pairs
  let U (i : Y) (j : Fin 2) := ![1-u i,u i] ((σ i).symm j)
  let V (i : Y) (j : Fin 2) := ![v i,1-v i] ((σ i).symm j)
  have out : Common e U V :=
    ⟨r,t,ht,hr,fun i => reindex (σ i).symm (hout i).1⟩
  refine ⟨U,V,sufficient he.le hc.le out,?_⟩
  rintro w S T ⟨hw,hw1,hs,hT⟩
  have row (i : Y) : score (S i) (T i) (P i) (Q i) - score (S i) (T i) (U i) (V i) ≤ g := by
    have hU : (fun j => U i (σ i j)) = ![1-u i,u i] := by
      funext j
      simp only [U,Equiv.symm_apply_apply]
    have hV : (fun j => V i (σ i j)) = ![v i,1-v i] := by
      funext j
      simp only [V,Equiv.symm_apply_apply]
    rw [score_perm (σ i) _ _ (P i) (Q i),score_perm (σ i) _ _ (U i) (V i),hP i,hQ i,hU,hV]
    obtain ⟨_,hu,hv,hb⟩ := hout i
    exact (score_loss (fun j => hs i (σ i j)) (fun j => hT i (σ i j)) hu hv).trans hb
  unfold Pay
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, w i * g := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (row i) (hw i)
    _ = g := by rw [← Finset.sum_mul,hw1,one_mul]
    _ < 0.000194 := hg

end Upper

/-- One approximating physical pair works against all valid payoff tables. -/
theorem from_binary_core (core : BinaryCore) : BinaryBound := by
  intro Y inst e P Q he h
  rcases lt_or_ge e (Real.sqrt 2 - 1) with hc | hc
  · rcases he.eq_or_lt with hzero | hpos
    · subst e
      exact Upper.exact_game (Upper.zero hc.le h)
    · exact Upper.interior core hpos hc h
  · exact Upper.exact_game (Upper.above hc h)

end Iarn4
end

/-! ## 08 · Planar -/

set_option autoImplicit false
noncomputable section
namespace Iarn4

variable {Y : Type}

/- A finite list of strict lower bounds and strict upper bounds can be met
   simultaneously whenever every lower bound is below every upper bound. -/
private theorem separateBounds (z : Y → ℝ) (L R : Finset Y)
    (h : ∀ i ∈ L, ∀ j ∈ R, z i < z j) :
    ∃ t : ℝ, (∀ i ∈ L, z i < t) ∧ (∀ j ∈ R, t < z j) := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · rcases R.eq_empty_or_nonempty with rfl | hR
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨j, _, hj⟩ := R.exists_min_image z hR
    exact ⟨z j - 1, by simp, fun k hk => lt_of_lt_of_le (by linarith) (hj k hk)⟩
  obtain ⟨i, hi, hmax⟩ := L.exists_max_image z hL
  rcases R.eq_empty_or_nonempty with rfl | hR
  · exact ⟨z i + 1, fun k hk => lt_of_le_of_lt (hmax k hk) (by linarith), by simp⟩
  obtain ⟨j, hj, hmin⟩ := R.exists_min_image z hR
  obtain ⟨t, hit, htj⟩ := exists_between (h i hi j hj)
  exact ⟨t, fun k hk => lt_of_le_of_lt (hmax k hk) hit,
    fun k hk => lt_of_lt_of_le htj (hmin k hk)⟩

variable [Fintype Y]

/- A contradictory family of strict affine inequalities in one variable
   has a certificate using at most two indices. A single constant obstruction
   is represented by taking both indices equal. -/
private theorem affineBlock (u v : Y → ℝ)
    (h : ¬ ∃ t : ℝ, ∀ i, u i + v i*t < 0) :
    ∃ i j : Y, ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      a*v i + (1-a)*v j = 0 ∧ 0 ≤ a*u i + (1-a)*u j := by
  classical
  by_contra hn
  let L := Finset.univ.filter (fun i => v i < 0)
  let R := Finset.univ.filter (fun i => 0 < v i)
  have sep : ∀ i ∈ L, ∀ j ∈ R, -u i / v i < -u j / v j := by
    intro i hi j hj
    have hvi := (Finset.mem_filter.mp hi).2
    have hvj := (Finset.mem_filter.mp hj).2
    rw [show -u i / v i = u i / -v i by rw [neg_div, div_neg],
      div_lt_div_iff₀ (neg_pos.mpr hvi) hvj]
    by_contra! hbad
    have hd : 0 < v j - v i := by linarith
    apply hn
    refine ⟨i, j, v j / (v j - v i), div_pos hvj hd, (div_lt_one hd).mpr ?_, ?_, ?_⟩
    · linarith
    · field_simp
      ring
    · field_simp
      nlinarith only [hbad]
  obtain ⟨t, htL, htR⟩ := separateBounds (fun i => -u i / v i) L R sep
  apply h
  refine ⟨t, fun i => ?_⟩
  rcases lt_trichotomy (v i) 0 with hi | hi | hi
  · have ht := (div_lt_iff_of_neg hi).mp (htL i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    linarith only [ht]
  · rw [hi, zero_mul, add_zero]
    by_contra! hu
    exact hn ⟨i, i, 1/2, by norm_num, by norm_num, by simp [hi], by linarith⟩
  · have ht := (lt_div_iff₀ hi).mp (htR i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    linarith only [ht]

theorem bracket (b d : Y → ℝ) (inside : ℝ → ℝ → Prop)
    (hpair : ∀ i j, ∃ x y, inside x y ∧ b i*x+d i*y < 0 ∧ b j*x+d j*y < 0)
    (hnod : ¬ ∃ x y, inside x y ∧ ∀ i, b i*x+d i*y < 0)
    (hmode : (∀ x y, inside x y) ∨
      (∃ c f : ℝ, (c ≠ 0 ∨ f ≠ 0) ∧ (∀ x y, inside x y → c*x+f*y < 0) ∧
        (∀ x y, c*x+f*y = -1 → inside x y))) :
    (∃ i j : Y, ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a*d i+(1-a)*d j=0 ∧ a*b i+(1-a)*b j ≤ 0) ∧
    (∃ i j : Y, ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a*d i+(1-a)*d j=0 ∧ 0 ≤ a*b i+(1-a)*b j) := by
  rcases hmode with hall | ⟨c, f, hcf, hneg, hline⟩
  · -- In the full plane, take the two vertical slices x = -1 and x = 1.
    have hs (x : ℝ) : ¬ ∃ y : ℝ, ∀ i, b i*x + d i*y < 0 := by
      rintro ⟨y, hy⟩
      exact hnod ⟨x, y, hall x y, hy⟩
    constructor
    · obtain ⟨i, j, a, ha, ha', hv, hu⟩ := affineBlock (fun i => b i*(-1)) d (hs (-1))
      exact ⟨i, j, a, ha, ha', hv, by linarith only [hu]⟩
    · exact affineBlock b d (by simpa only [mul_one] using hs 1)
  -- In the half-plane, restrict to the line through (r,s) in direction (f,-c).
  exfalso
  obtain ⟨r, s, hrs⟩ : ∃ r s : ℝ, c*r+f*s = -1 := by
    rcases hcf with hc | hf
    · exact ⟨-1/c, 0, by rw [mul_zero, add_zero]; field_simp⟩
    · exact ⟨0, -1/f, by rw [mul_zero, zero_add]; field_simp⟩
  let u := fun i => b i*r+d i*s
  let v := fun i => b i*f-d i*c
  have hblock : ¬ ∃ t : ℝ, ∀ i, u i+v i*t < 0 := by
    rintro ⟨t, ht⟩
    apply hnod
    refine ⟨r+f*t, s-c*t, hline _ _ ?_, fun i => ?_⟩
    · linarith only [hrs]
    · unfold u v at ht
      linarith only [ht i]
  obtain ⟨i, j, a, ha, ha', hv, hu⟩ := affineBlock u v hblock
  obtain ⟨x, y, hin, hi, hj⟩ := hpair i j
  have hxy := neg_pos.mpr (hneg x y hin)
  -- Every allowed pair witness is a positive multiple of a point on the line.
  have hcoord (k : Y) :
      b k*x+d k*y = u k * (-(c*x+f*y)) + v k * (r*y-s*x) := by
    unfold u v
    linear_combination (b k*x+d k*y) * hrs
  have hlt := add_lt_add (mul_neg_of_pos_of_neg ha hi)
    (mul_neg_of_pos_of_neg (sub_pos.mpr ha') hj)
  rw [hcoord i, hcoord j, zero_add] at hlt
  have heq : a*(u i * (-(c*x+f*y)) + v i * (r*y-s*x)) +
      (1-a)*(u j * (-(c*x+f*y)) + v j * (r*y-s*x)) =
      (a*u i+(1-a)*u j) * (-(c*x+f*y)) := by
    linear_combination (r*y-s*x) * hv
  rw [heq] at hlt
  exact (not_lt_of_ge (mul_nonneg hu hxy.le)) hlt

end Iarn4
end

/-! ## 09 · Boundary -/

set_option autoImplicit false
noncomputable section
namespace Iarn4

def Inward (R T x y : ℝ) : Prop :=
  (T = R → y ≤ x) ∧ (-T = R → -y ≤ x)

def Endgame : Prop := ∀ {Y : Type} [Fintype Y] {e R T s g : ℝ},
  0 < e → e < 1/2 → 0 < R → |T| ≤ R → R ≤ e →
  0 < s → R^2+s^2 = e^2 → 0 < g → 0 < 1-e-R-s →
  ∀ (m d p D : Y → ℝ),
  (∀ i, m i ≤ 1 ∧ 0 < p i ∧ p i < 1 ∧ 0 < D i ∧ p i = m i^2-d i^2 ∧
    2*((1-R)*m i-T*d i) = (1-e-R-s)*(1+p i) ∧
    2*D i*p i = (1-p i)*(m i+|d i|)) →
  (∀ i j, ∃ X H Z : ℝ, |H| ≤ X ∧ X^2+Z^2 = e^2 ∧
    g*D i+(m i-1)*(X-R)+d i*(H-T)+s-Z ≤ 0 ∧
    g*D j+(m j-1)*(X-R)+d j*(H-T)+s-Z ≤ 0) →
  (¬ ∃ x y : ℝ, Inward R T x y ∧ ∀ i, (m i-(1-R/s))*x+d i*y < 0) →
  g < 0.000194

end Iarn4
end

/-! ## 10 · Finish -/

set_option autoImplicit false
noncomputable section
namespace Iarn4

open ReadoutBounds

variable {e R T s g : ℝ}

/- The normalized contact value k lies strictly between zero and one.
   Take the smaller root of 2w = k(1+w²). -/
private theorem contactPoint
    (he : 0 < e) (he' : e < 1/2) (hR : 0 < R) (hT : |T| ≤ R) (hRe : R ≤ e)
    (hs : 0 < s) (hcircle : R^2+s^2 = e^2) (hgap : 0 < 1-e-R-s) :
    ∃ w, Point e R s (1-R/s) ((1-e-R-s)/(1-R)) (T/(1-R)) w := by
  let k := (1-e-R-s)/(1-R)
  have hR' : 0 < 1-R := by linarith only [he', hRe]
  have hk0 : 0 < k := div_pos hgap hR'
  have hk1 : k < 1 := (div_lt_one hR').mpr (by linarith only [he, hs])
  have hcontact : 1-e-R-s = k*(1-R) := (div_mul_cancel₀ _ hR'.ne').symm
  have hh : |T/(1-R)| ≤ 1-k := by
    rw [abs_div, abs_of_pos hR', div_le_iff₀ hR']
    linarith only [hT, hRe, hs, hcontact]
  let z := Real.sqrt (1-k^2)
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hz' : z^2 = 1-k^2 := Real.sq_sqrt (by nlinarith only [hk0, hk1])
  have hden : 0 < 1+z := by linarith only [hz]
  refine ⟨k/(1+z), he, hR.le, hs, hcircle, hcontact, ?_, hk0, hh, div_pos hk0 hden,
    (div_lt_one hden).mpr (by linarith only [hk1, hz]), ?_⟩
  · rw [sub_sub_cancel, div_mul_cancel₀ _ hs.ne']
  · change 2*(k/(1+z)) = k*(1+(k/(1+z))^2)
    field_simp
    nlinarith only [hz']

private def StrictInward (R T x y : ℝ) : Prop :=
  (T = R → y < x) ∧ (-T = R → -y < x)

/- The two faces cannot both be active at a positive radius. -/
private theorem strictMode (hR : 0 < R) (T : ℝ) :
    (∀ x y, StrictInward R T x y) ∨
    (∃ c f : ℝ, (c ≠ 0 ∨ f ≠ 0) ∧ (∀ x y, StrictInward R T x y → c*x+f*y < 0) ∧
      (∀ x y, c*x+f*y = -1 → StrictInward R T x y)) := by
  by_cases hp : T = R
  · have hn : -T ≠ R := by linarith only [hp, hR]
    refine Or.inr ⟨-1, 1, Or.inl (by norm_num), fun x y h => ?_, fun x y h => ?_⟩
    · linarith only [h.1 hp]
    · exact ⟨fun _ => by linarith only [h], fun heq => (hn heq).elim⟩
  by_cases hn : -T = R
  · refine Or.inr ⟨-1, -1, Or.inl (by norm_num), fun x y h => ?_, fun x y h => ?_⟩
    · linarith only [h.2 hn]
    · exact ⟨fun heq => (hp heq).elim, fun _ => by linarith only [h]⟩
  exact Or.inl fun _ _ => ⟨fun heq => (hp heq).elim, fun heq => (hn heq).elim⟩

/- The supporting tangent bounds the change in the circle ordinate.
   Spending at most half the strict margin gD permits a positive radial shift. -/
private theorem shiftCut {m d D X H Z δ : ℝ}
    (hR : 0 < R) (hs : 0 < s) (hcircle : R^2+s^2 = e^2) (hX : X^2+Z^2 = e^2)
    (hm : m ≤ 1) (hδ : 0 < δ) (hcost : 2*(R/s)*δ ≤ g*D)
    (h : g*D+(m-1)*(X-R)+d*(H-T)+s-Z ≤ 0) :
    (m-(1-R/s))*(X-R+δ)+d*(H-T) < 0 := by
  have ht : R/s*(X-R) ≤ s-Z := by
    apply le_of_mul_le_mul_right _ hs
    rw [mul_right_comm, div_mul_cancel₀ _ hs.ne']
    nlinarith only [hX, hcircle, sq_nonneg (X-R), sq_nonneg (Z-s)]
  linarith only [h, ht, hcost, mul_pos (div_pos hR hs) hδ,
    mul_le_mul_of_nonneg_right hm hδ.le]

theorem endgame : Endgame := by
  intro Y _ e R T s g he he' hR hT hRe hs hcircle hg hgap m d p D hc hpairs hnod
  let A := 1-R/s
  let k := (1-e-R-s)/(1-R)
  let h := T/(1-R)
  obtain ⟨w, hpoint⟩ := contactPoint he he' hR hT hRe hs hcircle hgap
  have hp : ∀ i j, ∃ x y, StrictInward R T x y ∧
      (m i-A)*x+d i*y < 0 ∧ (m j-A)*x+d j*y < 0 := by
    intro i j
    obtain ⟨X,H,Z,hH,hX,hi,hj⟩ := hpairs i j
    have hD (l : Y) : 0 < g*D l := mul_pos hg (hc l).2.2.2.1
    let δ := min (g*D i) (g*D j) / (2*(R/s))
    have hden : 0 < 2*(R/s) := by positivity
    have hδ : 0 < δ := div_pos (lt_min (hD i) (hD j)) hden
    have hmin : 2*(R/s)*δ = min (g*D i) (g*D j) := mul_div_cancel₀ _ hden.ne'
    refine ⟨X-R+δ, H-T, ?_, shiftCut hR hs hcircle hX (hc i).1 hδ ?_ hi,
      shiftCut hR hs hcircle hX (hc j).1 hδ ?_ hj⟩
    · exact ⟨fun hT' => by linarith only [hT', hδ, (abs_le.mp hH).2],
        fun hT' => by linarith only [hT', hδ, (abs_le.mp hH).1]⟩
    · exact hmin.le.trans (min_le_left _ _)
    · exact hmin.le.trans (min_le_right _ _)
  have hn : ¬ ∃ x y, StrictInward R T x y ∧ ∀ i, (m i-A)*x+d i*y < 0 := by
    rintro ⟨x, y, hxy, hall⟩
    exact hnod ⟨x, y, ⟨fun ht => (hxy.1 ht).le, fun ht => (hxy.2 ht).le⟩, hall⟩
  obtain ⟨⟨i,j,a,ha,ha',had,hal⟩, ⟨u,v,b,hb,hb',hbd,hbh⟩⟩ :=
    bracket (fun i => m i-A) d (StrictInward R T) hp hn (strictMode hR T)
  let C : Y → Cut k h := fun l =>
    ⟨m l, d l, p l, D l, (hc l).1, (hc l).2.1, (hc l).2.2.1, (hc l).2.2.2.1.le,
      (hc l).2.2.2.2.1, by
        have hR' : 0 < 1-R := by linarith only [hRe, he']
        unfold h k
        field_simp
        linarith only [(hc l).2.2.2.2.2.1], (hc l).2.2.2.2.2.2⟩
  let G (i j : Y) (t : ℝ) (ht : 0 < t) (ht' : t < 1)
      (hd : t*d i+(1-t)*d j = 0) : ReadoutBounds.Group k h :=
    ⟨C i, C j, t, ht, ht', hd⟩
  have fits (i j : Y) (t : ℝ) (ht : 0 < t) (ht' : t < 1)
      (hd : t*d i+(1-t)*d j = 0) : (G i j t ht ht' hd).Fits e R s g := by
    obtain ⟨X,H,Z,_,hX,hi,hj⟩ := hpairs i j
    refine ⟨X,Z,hX,?_⟩
    change g*(t*D i+(1-t)*D j)+(t*m i+(1-t)*m j-1)*(X-R)+s-Z ≤ 0
    have hd' : (t*d i+(1-t)*d j)*(H-T) = 0 := by rw [hd, zero_mul]
    linarith only [hd', mul_nonpos_of_nonneg_of_nonpos ht.le hi,
      mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht').le hj]
  have hlo : (G i j a ha ha' had).M ≤ A := by
    change a*m i+(1-a)*m j ≤ A
    linarith only [hal]
  have hhi : A ≤ (G u v b hb hb' hbd).M := by
    change A ≤ b*m u+(1-b)*m v
    linarith only [hbh]
  exact (consequences _ _ hpoint hg.le hlo hhi (fits i j a ha ha' had)
    (fits u v b hb hb' hbd)).1

end Iarn4
end

/-! ## 11 · Rows -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iarn4.Binary
open Real Filter Topology
variable {e r t g p q U V a b u v : ℝ}

def A (r t : ℝ) := 1-r+t
def B (r t : ℝ) := 1-r-t
def S (e r : ℝ) := √(e^2-r^2)
def F (e r : ℝ) := 1-e-r-S e r
def aff (a b U V : ℝ) := √((a-U)*V) + √((b-V)*U)
def L (u v : ℝ) := 1/v-u
def W (u v : ℝ) := max (L u v) (L v u)
def rhs (r t p q u v : ℝ) := A r t*u + B r t*v + p*L u v + q*L v u

def Cuts (e r t g p q : ℝ) : Prop := ∀ u v : ℝ, 0 < u → 0 < v → u*v < 1 →
  2*F e r ≤ rhs r t p q u v + g*W u v

structure Zone (e r t : ℝ) : Prop where
  lo : 0 < e
  hi : e < 1/2
  left : |t| ≤ r
  right : r ≤ e

structure Law (p q : ℝ) : Prop where
  pv : 0 ≤ p
  qv : 0 ≤ q
  top : p+q ≤ 1

structure Move (p q g U V : ℝ) : Prop where
  l : p ≤ U
  r : q ≤ V
  cost : U-p+(V-q) ≤ g
  top : U+V ≤ 1

def Good (e r t U V : ℝ) : Prop :=
  A r t * B r t < B r t * U + A r t * V ∨ F e r < aff (A r t) (B r t) U V

namespace Zone
variable (z : Zone e r t)
include z
theorem r0 : 0 ≤ r := (abs_nonneg _).trans z.left
theorem a0 : 0 < A r t := by
  unfold A
  linarith only [(abs_le.mp z.left).1,z.right,z.hi]
theorem b0 : 0 < B r t := by
  unfold B
  linarith only [(abs_le.mp z.left).2,z.right,z.hi]
theorem a1 : A r t ≤ 1 := by unfold A; linarith only [(abs_le.mp z.left).2]
theorem b1 : B r t ≤ 1 := by unfold B; linarith only [(abs_le.mp z.left).1]
theorem circle : r^2 + S e r ^ 2 = e^2 := by
  have h : 0 ≤ e^2-r^2 := by nlinarith only [z.r0,z.right]
  unfold S
  rw [sq_sqrt h]; ring
theorem aF : F e r ≤ A r t := by
  unfold F S A
  linarith only [(abs_le.mp z.left).1,z.right,sqrt_nonneg (e^2-r^2)]
theorem bF : F e r ≤ B r t := by
  unfold F S B
  linarith only [(abs_le.mp z.left).2,z.right,sqrt_nonneg (e^2-r^2)]
theorem gap : F e r < √(A r t * B r t) := by
  have h1 : t^2 ≤ e^2 := by
    nlinarith only [sq_abs t, abs_nonneg t,z.left.trans z.right]
  have h2 : (1-e-r)^2 < A r t * B r t := by
    unfold A B
    nlinarith only [h1, mul_pos z.lo (show 0 < 1-e-r by linarith only [z.hi,z.right])]
  have h3 := sq_sqrt (mul_pos z.a0 z.b0).le
  unfold F S
  nlinarith only [sqrt_nonneg (A r t*B r t),h2,h3,sqrt_nonneg (e^2-r^2),
    show 0 < 1-e-r by linarith only [z.hi,z.right]]
end Zone

theorem Lpos (hv : 0 < v) (huv : u*v < 1) : 0 < L u v :=
  sub_pos.mpr ((lt_div_iff₀ hv).mpr huv)

theorem Wpos (hv : 0 < v) (huv : u*v < 1) : 0 < W u v :=
  lt_of_lt_of_le (Lpos hv huv) (le_max_left _ _)

theorem bin_cut (h : Bin e r t p q) : Cuts e r t 0 p q := by
  obtain ⟨_,_,P,Q,i,j,hi,hj,ha,hb,hf⟩ := h
  intro u v hu hv huv
  have h1 := ReadoutBridge.endpoint (z := ![u,1/v]) (u:=u) (v:=v)
    P Q hi hj ha hb hf (by
      intro k
      fin_cases k
      · exact ⟨hu,le_rfl, by change v*u ≤ 1; rw [mul_comm]; exact huv.le⟩
      · exact ⟨by exact one_div_pos.mpr hv, ((lt_div_iff₀ hv).mpr huv).le,
          by change v*(1/v) ≤ 1; rw [one_div,mul_inv_cancel₀ hv.ne']⟩)
  simp [Fin.sum_univ_two] at h1
  unfold F S rhs A B L
  rw [zero_mul,add_zero]
  simp only [div_eq_mul_inv,one_mul] at *
  linarith only [h1]

theorem move_cut (h : Bin e r t U V) (d : Move p q g U V) : Cuts e r t g p q := by
  intro u v hu hv huv
  have c := bin_cut h u v hu hv huv
  have l := mul_le_mul_of_nonneg_left (le_max_left (L u v) (L v u)) (sub_nonneg.mpr d.l)
  have m := mul_le_mul_of_nonneg_left (le_max_right (L u v) (L v u)) (sub_nonneg.mpr d.r)
  have n := mul_le_mul_of_nonneg_right d.cost (Wpos hv huv).le
  unfold rhs W at *
  linarith only [c,l,m,n]

theorem scaled (h : 0 ≤ a) (k : 0 ≤ b) (hz : 0 ≤ u) :
    √((a*u)*(b*u)) = √(a*b)*u := by
  rw [show (a*u)*(b*u) = a*b*u^2 by ring, sqrt_mul (mul_nonneg h k),sqrt_sq hz]

theorem above (z : Zone e r t) (l : Law U V)
    (h : A r t * B r t ≤ B r t * U + A r t * V) : Bin e r t U V := by
  let a := A r t
  let b := B r t
  let w := min (1-V) (U/a)
  have ha : 0 < a := z.a0
  have hb : 0 < b := z.b0
  have ha' : a ≤ 1 := z.a1
  have hb' : b ≤ 1 := z.b1
  have hu : U ≤ w := by
    exact le_min (by linarith only [l.top]) ((le_div_iff₀ ha).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left ha' l.pv]))
  have hv : w ≤ 1-V := min_le_left _ _
  have hw := l.pv.trans hu
  have hw' : 0 ≤ 1-w := by linarith only [hv,l.qv]
  have x : a*w ≤ U := by rw [mul_comm]; exact (le_div_iff₀ ha).mp (min_le_right _ _)
  have y : b*(1-w) ≤ V := by
    change a*b ≤ b*U+a*V at h
    have y1 : (b-V)/b ≤ w := by
      refine le_min ((div_le_iff₀ hb).mpr ?_) ((div_le_div_iff₀ hb ha).mpr ?_)
      · nlinarith only [mul_le_mul_of_nonneg_left hb' l.qv]
      · linarith only [h]
    linarith only [(div_le_iff₀ hb).mp y1]
  refine ⟨?_,?_,?_,?_,![a*(1-w),a*w],![b*(1-w),b*w],?_,?_,?_,?_,?_⟩
  · intro j; fin_cases j <;> simp <;> linarith only [l.pv,l.qv,l.top]
  · intro j; fin_cases j <;> simp <;> linarith only [l.pv,l.qv,l.top]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · intro j; fin_cases j
    · exact ⟨mul_nonneg ha.le hw', by
        change a*(1-w) ≤ 1-U; nlinarith only [mul_le_mul_of_nonneg_right ha' hw',hu]⟩
    · exact ⟨mul_nonneg ha.le hw,x⟩
  · intro j; fin_cases j
    · exact ⟨mul_nonneg hb.le hw',y⟩
    · exact ⟨mul_nonneg hb.le hw, by
        change b*w ≤ 1-V; nlinarith only [mul_le_mul_of_nonneg_right hb' hw,hv]⟩
  · simp [Fin.sum_univ_two,a,A]; ring
  · simp [Fin.sum_univ_two,b,B]; ring
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [scaled ha.le hb.le hw',scaled ha.le hb.le hw]
    change F e r ≤ √(a*b)*(1-w)+√(a*b)*w
    linarith only [show F e r < √(a*b) from z.gap]


theorem below (ha : 0 < a) (hb : 0 < b) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : b*U+a*V < a*b) : U < a ∧ V < b := by
  constructor
  · apply lt_of_mul_lt_mul_left _ hb.le; linarith only [h,mul_nonneg ha.le hV]
  · apply lt_of_mul_lt_mul_left _ ha.le; linarith only [h,mul_nonneg hb.le hU]

theorem install (z : Zone e r t) (l : Law U V)
    (h : F e r ≤ aff (A r t) (B r t) U V) : Bin e r t U V := by
  let a := A r t
  let b := B r t
  by_cases hs : a*b ≤ b*U+a*V
  · exact above z l hs
  obtain ⟨hU,hV⟩ := below z.a0 z.b0 l.pv l.qv (lt_of_not_ge hs)
  refine ⟨?_,?_,?_,?_,![a-U,U],![V,b-V],?_,?_,?_,?_,?_⟩
  · intro j; fin_cases j <;> simp <;> linarith only [l.pv,l.qv,l.top]
  · intro j; fin_cases j <;> simp <;> linarith only [l.pv,l.qv,l.top]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
  · intro j; fin_cases j
    · exact ⟨(sub_nonneg.mpr hU.le),by change A r t-U ≤ 1-U; linarith only [z.a1]⟩
    · exact ⟨l.pv,le_rfl⟩
  · intro j; fin_cases j
    · exact ⟨l.qv,le_rfl⟩
    · exact ⟨sub_nonneg.mpr hV.le,by change B r t-V ≤ 1-V; linarith only [z.b1]⟩
  · simp [Fin.sum_univ_two,a,A]
  · simp [Fin.sum_univ_two,b,B]
  · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    rw [mul_comm U]; exact h

theorem Good.bin (z : Zone e r t) (l : Law U V) (h : Good e r t U V) : Bin e r t U V :=
  h.elim (fun l' => above z l l'.le) (fun r' => install z l r'.le)

theorem on_line (z : Zone e r t) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (h : B r t * U + A r t * V = A r t * B r t) :
    U+V ≤ 1 ∧ Good e r t U V := by
  let a := A r t
  let b := B r t
  let w := U/a
  have ha : 0 < a := z.a0
  have hb : 0 < b := z.b0
  have hw : 0 ≤ w := div_nonneg hU ha.le
  have hu : a*w = U := by unfold w; field_simp
  have hv : b*(1-w) = V := by
    change b*U+a*V=a*b at h
    apply mul_left_cancel₀ ha.ne'
    linear_combination -h - b*hu
  have hw' : 0 ≤ 1-w := nonneg_of_mul_nonneg_right (hv.symm ▸ hV) hb
  constructor
  · have s := mul_le_mul_of_nonneg_right (show a ≤ 1 from z.a1) hw
    have s' := mul_le_mul_of_nonneg_right (show b ≤ 1 from z.b1) hw'
    linarith only [s,s',hu,hv]
  right
  change F e r < aff a b U V
  unfold aff
  rw [← hu, ← hv,show a-a*w=a*(1-w) by ring,show b-b*(1-w)=b*w by ring,
    mul_comm (b*w),scaled ha.le hb.le hw',scaled ha.le hb.le hw]
  linarith only [show F e r < √(a*b) from z.gap]

theorem Move.law (l : Law p q) (d : Move p q g U V) : Law U V :=
  ⟨l.pv.trans d.l,l.qv.trans d.r,d.top⟩

theorem fill (z : Zone e r t) (l : Law p q) (hg : 0 ≤ g)
    (h : A r t*B r t ≤ B r t*(p+g)+A r t*q ∨ A r t*B r t ≤ B r t*p+A r t*(q+g)) :
    ∃ U V, Move p q g U V ∧ Good e r t U V := by
  let a := A r t
  let b := B r t
  have ha : 0 < a := z.a0
  have hb : 0 < b := z.b0
  by_cases hs : a*b < b*p+a*q
  · exact ⟨p,q,⟨le_rfl,le_rfl,by simpa using hg,l.top⟩,Or.inl hs⟩
  have h0 := le_of_not_gt hs
  change a*b ≤ b*(p+g)+a*q ∨ a*b ≤ b*p+a*(q+g) at h
  rcases h with h | h
  · let x := (a*b-a*q)/b
    have hx : p ≤ x := (le_div_iff₀ hb).mpr (by linarith only [h0])
    have hx' : x ≤ p+g := (div_le_iff₀ hb).mpr (by linarith only [h])
    have hh : b*x+a*q=a*b := by unfold x; field_simp; ring
    obtain ⟨ht,hg'⟩ := on_line z (l.pv.trans hx) l.qv hh
    exact ⟨x,q,⟨hx,le_rfl,by linarith only [hx'],ht⟩,hg'⟩
  · let y := (a*b-b*p)/a
    have hy : q ≤ y := (le_div_iff₀ ha).mpr (by linarith only [h0])
    have hy' : y ≤ q+g := (div_le_iff₀ ha).mpr (by linarith only [h])
    have hh : b*p+a*y=a*b := by unfold y; field_simp; ring
    obtain ⟨ht,hg'⟩ := on_line z l.pv (l.qv.trans hy) hh
    exact ⟨p,y,⟨le_rfl,hy,by linarith only [hy'],ht⟩,hg'⟩

end Iarn4.Binary
end

/-! ## 12 · Contact -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iarn4.Binary
open Real Filter Topology
variable {e r t g p q U V a b u v : ℝ}

def M (u v : ℝ) := (u+v)/2
def D (u v : ℝ) := (v-u)/2

structure Act (e r t g p q : ℝ) where
  U : ℝ
  V : ℝ
  u : ℝ
  v : ℝ
  mv : Move p q g U V
  ur : U < A r t
  vr : V < B r t
  up : 0 < u
  vp : 0 < v
  prod : u*v < 1
  sq₁ : (A r t-U)*u^2 = V
  sq₂ : (B r t-V)*v^2 = U
  touch : F e r = (A r t-U)*u+(B r t-V)*v
  tight : 2*F e r = rhs r t p q u v + g*W u v

def Stable (e r t g p q : ℝ) : Prop :=
  ∃ U V, Move p q g U V ∧ Good e r t U V

def Dir (e r _t x y u v : ℝ) : Prop :=
  ∃ z : ℝ, r*x+S e r*z < 0 ∧ (M u v-1)*x+D u v*y < z

variable {Y : Type}
def Feas (e r t g : ℝ) (p q : Y → ℝ) :=
  Zone e r t ∧ 0 < g ∧ ∀ i, Cuts e r t g (p i) (q i)

def Smallest (e r t g : ℝ) (p q : Y → ℝ) :=
  Feas e r t g p q ∧
  (∀ R T G, Feas e R T G p q → 0.000001 ≤ G → g ≤ G)

def LowerAt (e r t g p q x y : ℝ) : Prop :=
  ∀ᶠ l : ℝ in 𝓝[>] 0, Zone e (r+l*x) (t+l*y) →
    ∃ g' : ℝ, g' < g ∧ Cuts e (r+l*x) (t+l*y) g' p q
end Iarn4.Binary
end

/-! ## 13 · Allocation -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iarn4.Binary
open Real Filter Topology
variable {e r t g p q U V a b u v : ℝ}

/- Allocate the repair budget between the two error probabilities. -/
structure Split (a b p q g U V : ℝ) : Prop where
  mv : Move p q g U V
  full : U-p+(V-q) = g
  l : 0 < U
  r : 0 < V
  inside : b*U+a*V < a*b
  left : U = p ∨ U*(a-U) ≤ V*(b-V)
  right : V = q ∨ V*(b-V) ≤ U*(a-U)

theorem allocation (ha : 0 < a) (hb : 0 < b) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (l : Law p q) (hg : 0 < g)
    (ha' : b*(p+g)+a*q < a*b) (hb' : b*p+a*(q+g) < a*b) :
    ∃ U V, Split a b p q g U V := by
  let H := fun x : ℝ => (p+x)*(a-(p+x))-(q+g-x)*(b-(q+g-x))
  obtain ⟨x,hx,hx',hl,hr⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ≤ g ∧
      (x = 0 ∨ H x ≤ 0) ∧ (x = g ∨ 0 ≤ H x) := by
    rcases le_or_gt 0 (H 0) with h | h
    · exact ⟨0,le_rfl,hg.le,Or.inl rfl,Or.inr h⟩
    rcases le_or_gt (H g) 0 with h' | h'
    · exact ⟨g,hg.le,le_rfl,Or.inr h',Or.inl rfl⟩
    have co : Continuous H := by unfold H; fun_prop
    obtain ⟨x,⟨x0,xg⟩,hx⟩ := intermediate_value_Icc hg.le co.continuousOn
      (show (0:ℝ) ∈ Set.Icc (H 0) (H g) from ⟨h.le,h'.le⟩)
    exact ⟨x,x0,xg,Or.inr hx.le,Or.inr hx.ge⟩
  let U := p+x
  let V := q+g-x
  have hp : p ≤ U := le_add_of_nonneg_right hx
  have hq : q ≤ V := by unfold V; linarith only [hx']
  have hU := l.pv.trans hp
  have hV := l.qv.trans hq
  have ins : b*U+a*V < a*b := by
    unfold U V
    rcases le_total a b with h | h
    · nlinarith only [ha',mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx')]
    · nlinarith only [hb',mul_nonneg (sub_nonneg.mpr h) hx]
  have cost : U-p+(V-q) = g := by unfold U V; ring
  have top : U+V ≤ 1 := by
    apply le_of_mul_le_mul_left _ (mul_pos ha hb)
    nlinarith only [ins,mul_le_mul_of_nonneg_right ha1 (mul_nonneg hb.le hU),
      mul_le_mul_of_nonneg_right hb1 (mul_nonneg ha.le hV)]
  have du : U=p ∨ U*(a-U) ≤ V*(b-V) := by
    rcases hl with h | h
    · left; unfold U; rw [h,add_zero]
    · exact Or.inr (sub_nonpos.mp h)
  have dv : V=q ∨ V*(b-V) ≤ U*(a-U) := by
    rcases hr with h | h
    · left; unfold V; rw [h,add_sub_cancel_right]
    · exact Or.inr (sub_nonneg.mp h)
  obtain ⟨hu,hv⟩ := below ha hb hU hV ins
  refine ⟨U,V,⟨hp,hq,cost.le,top⟩,cost,?_,?_,ins,du,dv⟩
  · by_contra! hz
    have vpos : 0 < V := by linarith only [cost,hz,hg,l.pv,l.qv]
    rcases dv with dv | dv
    · linarith only [dv,cost,hz,hg,l.pv]
    · nlinarith only [dv,mul_pos vpos (sub_pos.mpr hv),
        mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr hu.le)]
  · by_contra! hz
    have upos : 0 < U := by linarith only [cost,hz,hg,l.pv,l.qv]
    rcases du with du | du
    · linarith only [du,cost,hz,hg,l.qv]
    · nlinarith only [du,mul_pos upos (sub_pos.mpr hu),
        mul_nonpos_of_nonpos_of_nonneg hz (sub_nonneg.mpr hv.le)]

theorem sq_coord (h : U < a) (h' : 0 < V) :
    ∃ u : ℝ, 0 < u ∧ (a-U)*u^2 = V ∧ √((a-U)*V) = (a-U)*u := by
  have h0 := sub_pos.mpr h
  let u := √(V/(a-U))
  have hu : 0 < u := sqrt_pos.mpr (div_pos h' h0)
  have hu' : (a-U)*u^2 = V := by
    unfold u
    rw [sq_sqrt (div_pos h' h0).le]
    field_simp
  refine ⟨u,hu,hu',?_⟩
  rw [show (a-U)*V = ((a-U)*u)^2 by linear_combination -(a-U)*hu',
    sqrt_sq (mul_pos h0 hu).le]

theorem order_L (hu : 0 < u) (hv : 0 < v) (huv : u*v < 1) (h : v ≤ u) :
    L v u ≤ L u v := by
  have m := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr huv.le)
  unfold L
  field_simp
  linarith only [m,h]

theorem match_L (h : Split a b p q g U V) (ha : U < a) (hb : V < b)
    (hu : 0 < u) (hv : 0 < v) (huv : u*v < 1)
    (su : (a-U)*u^2=V) (sv : (b-V)*v^2=U) :
    (U-p)*L u v+(V-q)*L v u = g*W u v := by
  have hh : (a-U)*(b-V)*(u^2-v^2) = V*(b-V)-U*(a-U) := by
    linear_combination (b-V)*su-(a-U)*sv
  have h0 := mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hl : (U-p)*L u v = (U-p)*W u v := by
    rcases h.left with f | f
    · rw [f,sub_self,zero_mul,zero_mul]
    have hvu : v ≤ u := by
      have h1 := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr f).trans hh.ge) h0
      nlinarith only [h1,hu,hv]
    rw [W,max_eq_left (order_L hu hv huv hvu)]
  have hr : (V-q)*L v u = (V-q)*W u v := by
    rcases h.right with f | f
    · rw [f,sub_self,zero_mul,zero_mul]
    have huv' : u ≤ v := by
      have h1 := nonpos_of_mul_nonpos_right (hh.le.trans (sub_nonpos.mpr f)) h0
      nlinarith only [h1,hu,hv]
    rw [W,max_eq_right (order_L hv hu (by rwa [mul_comm]) huv')]
  rw [hl,hr,← add_mul,h.full]

theorem contact_or_good (z : Zone e r t) (l : Law p q) (hg : 0 < g)
    (c : Cuts e r t g p q) : Stable e r t g p q ∨ Nonempty (Act e r t g p q) := by
  let a := A r t
  let b := B r t
  by_cases hs : a*b ≤ b*(p+g)+a*q ∨ a*b ≤ b*p+a*(q+g)
  · exact Or.inl (fill z l hg.le hs)
  push Not at hs
  obtain ⟨U,V,h⟩ := allocation z.a0 z.b0 z.a1 z.b1 l hg hs.1 hs.2
  obtain ⟨hU,hV⟩ := below z.a0 z.b0 h.l.le h.r.le h.inside
  obtain ⟨u,hu,su,eu⟩ := sq_coord hU h.r
  obtain ⟨v,hv,sv,ev⟩ := sq_coord hV h.l
  have huv : u*v < 1 := by
    have h1 : (a-U)*(b-V)*(u*v)^2 = V*U := by
      rw [mul_pow, mul_mul_mul_comm, su, sv]
    have h2 : V*U < (a-U)*(b-V) := by
      linarith only [show b*U+a*V < a*b from h.inside]
    have h3 := lt_of_mul_lt_mul_left (show (a-U)*(b-V)*(u*v)^2 < (a-U)*(b-V)*1 by
      rw [h1,mul_one]; exact h2) (mul_pos (sub_pos.mpr hU) (sub_pos.mpr hV)).le
    nlinarith only [h3]
  have m := match_L h hU hV hu hv huv su sv
  have iu : V*(1/u)=(a-U)*u := by
    field_simp
    change (a-U)*u^2 = V at su
    linarith only [su]
  have iv : U*(1/v)=(b-V)*v := by
    field_simp
    change (b-V)*v^2 = U at sv
    linarith only [sv]
  have heq : 2*aff a b U V = rhs r t p q u v+g*W u v := by
    change √((a-U)*V) = (a-U)*u at eu
    change √((b-V)*U) = (b-V)*v at ev
    rw [aff,eu,ev,← m]
    change _ = a*u+b*v+p*L u v+q*L v u+_
    unfold L
    linarith only [iu,iv]
  have f := c u v hu hv huv
  rw [← heq] at f
  rcases (show F e r ≤ aff a b U V by linarith only [f]).lt_or_eq with f' | f'
  · exact Or.inl ⟨U,V,h.mv,Or.inr f'⟩
  right
  refine ⟨⟨U,V,u,v,h.mv,hU,hV,hu,hv,huv,su,sv,?_,by rw [f'];exact heq⟩⟩
  change F e r = (a-U)*u+(b-V)*v
  rw [f',aff]
  exact congrArg₂ (·+·) eu ev

end Iarn4.Binary
end

/-! ## 14 · Slopes -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iarn4.Binary
open Real Filter Topology
variable {e r t g p q U V a b u v : ℝ}

theorem osc (hu : 0 < u) (hv : 0 < v) (h : u*v < 1) :
    2*(W u v/2)*(u*v) = (1-u*v)*(M u v+|D u v|) := by
  rcases le_total u v with f|f
  · rw [abs_of_nonneg (show 0 ≤ D u v by unfold D; linarith only [f]),
      W,max_eq_right (order_L hv hu (by rwa [mul_comm]) f)]
    unfold M D L
    field_simp
    ring
  · rw [abs_of_nonpos (show D u v ≤ 0 by unfold D; linarith only [f]),
      W,max_eq_left (order_L hu hv h f)]
    unfold M D L
    field_simp
    ring

namespace Act
variable (c : Act e r t g p q)
include c
theorem fitting (z : Zone e r t) (l : Law p q) : Bin e r t c.U c.V := by
  apply install z (c.mv.law l)
  unfold aff
  have h₁ : √((A r t-c.U)*c.V) = (A r t-c.U)*c.u := by
    rw [show (A r t-c.U)*c.V = ((A r t-c.U)*c.u)^2 by
          linear_combination -(A r t-c.U)*c.sq₁,
        sqrt_sq (mul_pos (sub_pos.mpr c.ur) c.up).le]
  have h₂ : √((B r t-c.V)*c.U) = (B r t-c.V)*c.v := by
    rw [show (B r t-c.V)*c.U = ((B r t-c.V)*c.v)^2 by
          linear_combination -(B r t-c.V)*c.sq₂,
        sqrt_sq (mul_pos (sub_pos.mpr c.vr) c.vp).le]
  rw [h₁,h₂,c.touch]

theorem fpos : 0 < F e r := by
  rw [c.touch]
  exact add_pos (mul_pos (sub_pos.mpr c.ur) c.up) (mul_pos (sub_pos.mpr c.vr) c.vp)

theorem touch_line :
    2*((1-r)*M c.u c.v-t*D c.u c.v) = (1-e-r-S e r)*(1+c.u*c.v) := by
  have hn : A r t*c.u+B r t*c.v = F e r*(1+c.u*c.v) := by
    rw [c.touch]
    linear_combination -c.v*c.sq₁ - c.u*c.sq₂
  unfold A B F at hn
  unfold M D
  linarith only [hn]

theorem small (z : Zone e r t) : M c.u c.v < 1 := by
  have h : (c.u+c.v)*F e r < 2*F e r := by
    have hl := c.touch_line
    unfold D M at hl
    have l := mul_le_mul_of_nonneg_right z.aF c.up.le
    have k := mul_le_mul_of_nonneg_right z.bF c.vp.le
    have f := mul_lt_mul_of_pos_left c.prod c.fpos
    unfold F A B at *
    linarith only [hl,l,k,f]
  have h' := lt_of_mul_lt_mul_right h c.fpos.le
  unfold M; linarith only [h']

theorem step {X H : ℝ} (h : Bin e X H p q) :
    g*(W c.u c.v/2)+(M c.u c.v-1)*(X-r)+D c.u c.v*(H-t)+S e r-S e X ≤ 0 := by
  have f := bin_cut h c.u c.v c.up c.vp c.prod
  have l := c.tight
  unfold rhs A B F at l f
  unfold M D
  linarith only [l,f]

end Act
end Iarn4.Binary
end

/-! ## 15 · Perturb -/

/-! IARN-004. A strict row can be moved towards the original law. At a
contact point, a strict first-order direction makes the row strict. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Iarn4.Binary
open Real Filter Topology
variable {e r t g p q x y : ℝ}

private theorem strict0 (f h : ℝ → ℝ) (cf : Continuous f) (ch : Continuous h)
    (lt : f 0 < h 0) : ∀ᶠ s : ℝ in 𝓝[>] 0, f s < h s := by
  have ht : Tendsto (fun s => h s - f s) (𝓝[>] 0) (𝓝 (h 0 - f 0)) :=
    ((ch.sub cf).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (lt_mem_nhds (sub_pos.mpr lt))] with s hs
  exact sub_pos.mp hs

private theorem right_pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s :=
  self_mem_nhdsWithin

private theorem good_near (R T U V : ℝ → ℝ) (cr : Continuous R) (ct : Continuous T)
    (cu : Continuous U) (cv : Continuous V) (h : Good e (R 0) (T 0) (U 0) (V 0)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Good e (R s) (T s) (U s) (V s) := by
  rcases h with h|h
  · filter_upwards [strict0 (fun s => A (R s) (T s) * B (R s) (T s))
      (fun s => B (R s) (T s) * U s + A (R s) (T s) * V s)
      (by unfold A B; fun_prop) (by unfold A B; fun_prop) h] with s hs
    exact Or.inl hs
  · filter_upwards [strict0 (fun s => F e (R s))
      (fun s => aff (A (R s) (T s)) (B (R s) (T s)) (U s) (V s))
      (by unfold F S; fun_prop) (by unfold aff A B; fun_prop) h] with s hs
    exact Or.inr hs

/-- Moving a short distance along the segment towards the original
law strictly decreases the available budget and preserves the row. -/
private theorem reduce_budget {U V : ℝ} (l : Law p q) (hg : 0 < g) (z : Zone e r t)
    (m : Move p q g U V) (h : Good e r t U V) :
    ∃ g' : ℝ, g' < g ∧ Cuts e r t g' p q := by
  have near := good_near (e := e) (fun _ => r) (fun _ => t)
    (fun s => U+s*(p-U)) (fun s => V+s*(q-V))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by simpa using h)
  have top := strict0 (fun s => s) (fun _ => 1) (by fun_prop) (by fun_prop) zero_lt_one
  obtain ⟨s,hs,hu,hgood⟩ := (right_pos.and (top.and near)).exists
  have hs' : 0 ≤ 1-s := sub_nonneg.mpr hu.le
  have m' : Move p q ((1-s)*g) (U+s*(p-U)) (V+s*(q-V)) := by
    constructor
    · linarith only [mul_le_mul_of_nonneg_left m.l hs']
    · linarith only [mul_le_mul_of_nonneg_left m.r hs']
    · linarith only [mul_le_mul_of_nonneg_left m.cost hs']
    · linarith only [m.top,mul_le_mul_of_nonneg_left m.l hs.le,
        mul_le_mul_of_nonneg_left m.r hs.le]
  exact ⟨(1-s)*g,by linarith only [mul_pos hs hg],move_cut (Good.bin z (m'.law l) hgood) m'⟩

theorem stable_lower (l : Law p q) (hg : 0 < g) (h : Stable e r t g p q) :
    LowerAt e r t g p q x y := by
  obtain ⟨U,V,m,h⟩ := h
  have near := good_near (e := e) (fun s => r+s*x) (fun s => t+s*y) (fun _ => U) (fun _ => V)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by simpa using h)
  exact near.mono fun _ hh z => reduce_budget l hg z m hh

/-- A strict first-order inequality absorbs any fixed quadratic term. -/
private theorem root_lower {a b c z : ℝ} (h : 2*a*z < b) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, a+s*z ≤ √(a^2+s*b-s^2*c) := by
  have near := strict0 (fun s => 2*a*z+s*(z^2+c)) (fun _ => b)
    (by fun_prop) (by fun_prop) (by simpa using h)
  filter_upwards [right_pos,near] with s hs hh
  apply Real.le_sqrt_of_sq_le
  linarith only [mul_lt_mul_of_pos_left hh hs]

private theorem circle_lower {z : ℝ} (h : r*x+S e r*z < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Zone e (r+s*x) (t+s*y) → S e r+s*z ≤ S e (r+s*x) := by
  by_cases hr : r^2 ≤ e^2
  · have hs : (S e r)^2 = e^2-r^2 := Real.sq_sqrt (sub_nonneg.mpr hr)
    have near := root_lower (c := x^2) (show 2*S e r*z < -2*r*x by linarith only [h])
    filter_upwards [near] with s hh
    intro _
    rw [hs,show e^2-r^2+s*(-2*r*x)-s^2*x^2 = e^2-(r+s*x)^2 by ring] at hh
    exact hh
  · have near := strict0 (fun _ => e^2) (fun s => (r+s*x)^2)
      (by fun_prop) (by fun_prop) (by simpa using lt_of_not_ge hr)
    filter_upwards [near] with s hh
    intro zone
    exact False.elim ((not_lt.mpr (pow_le_pow_left₀ zone.r0 zone.right 2)) hh)

private theorem component_lower {a u V d z : ℝ} (ha : 0 < a) (hu : 0 < u)
    (sq : a*u^2 = V) (h : 2*z < d*u) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, a*u+s*z ≤ √((a+s*d)*V) := by
  have hd : 2*(a*u)*z < d*V := by
    rw [← sq]
    linarith only [mul_lt_mul_of_pos_left h (mul_pos ha hu)]
  filter_upwards [root_lower (c := 0) hd] with s hh
  rw [show (a+s*d)*V = (a*u)^2+s*(d*V)-s^2*0 by rw [← sq]; ring]
  exact hh

theorem active_lower (l : Law p q) (hg : 0 < g) (c : Act e r t g p q)
    (d : Dir e r t x y c.u c.v) : LowerAt e r t g p q x y := by
  obtain ⟨z,hz,hd⟩ := d
  let ε := (z-((M c.u c.v-1)*x+D c.u c.v*y))/4
  let z₁ := (-x+y)*c.u/2-ε
  let z₂ := (-x-y)*c.v/2-ε
  have hε : 0 < ε := div_pos (sub_pos.mpr hd) (by norm_num)
  have h₁ : 2*z₁ < (-x+y)*c.u := by unfold z₁; linarith only [hε]
  have h₂ : 2*z₂ < (-x-y)*c.v := by unfold z₂; linarith only [hε]
  have hsum : 0 < z₁+z₂+x+z := by
    unfold z₁ z₂ ε
    unfold M D at hd ⊢
    linarith only [hd]
  have n₁ := component_lower (sub_pos.mpr c.ur) c.up c.sq₁ h₁
  have n₂ := component_lower (sub_pos.mpr c.vr) c.vp c.sq₂ h₂
  unfold LowerAt
  filter_upwards [right_pos,circle_lower (t := t) (y := y) hz,n₁,n₂] with s hs hc ha hb
  intro zone
  apply reduce_budget l hg zone c.mv
  right
  unfold aff
  rw [show A (r+s*x) (t+s*y)-c.U = A r t-c.U+s*(-x+y) by unfold A; ring,
      show B (r+s*x) (t+s*y)-c.V = B r t-c.V+s*(-x-y) by unfold B; ring]
  have ht := c.touch
  unfold F at ht ⊢
  linarith only [ht,hc zone,ha,hb,mul_pos hs hsum]

end Iarn4.Binary
end

/-! ## 16 · Compact -/

set_option autoImplicit false
noncomputable section
namespace Iarn4.Binary
open Filter Topology

variable {Y : Type} {e r t g : ℝ} {p q : Y → ℝ}

private def budgetBox (e : ℝ) (p q : Y → ℝ) : Set (ℝ × ℝ × ℝ) :=
  Set.Icc (0,-e,0.000001) (e,e,2) ∩
    {z | |z.2.1| ≤ z.1 ∧ ∀ i, Cuts e z.1 z.2.1 z.2.2 (p i) (q i)}

private theorem compactBox : IsCompact (budgetBox e p q) := by
  apply isCompact_Icc.inter_right
  rw [Set.ofPred_and]
  refine (isClosed_le (by fun_prop) (by fun_prop)).inter ?_
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  unfold Cuts
  repeat' (rw [Set.ofPred_forall]; apply isClosed_iInter; intro)
  unfold F S rhs A B
  exact isClosed_le (by fun_prop) (by fun_prop)

private theorem inBox (hf : Feas e r t g p q) (hl : 0.000001 ≤ g) (hu : g ≤ 2) :
    (r,t,g) ∈ budgetBox e p q := by
  have hT := abs_le.mp (hf.1.left.trans hf.1.right)
  exact ⟨⟨⟨hf.1.r0, hT.1, hl⟩, hf.1.right, hT.2, hu⟩, hf.1.left, hf.2.2⟩

theorem optimum (he : 0 < e) (hc : e < 1/2) (l : ∀ i, Law (p i) (q i)) :
    ∃ r t g, Smallest e r t g p q := by
  have hz : Zone e 0 0 := ⟨he, hc, by simp, he.le⟩
  have hstart : Feas e 0 0 1 p q := by
    refine ⟨hz, zero_lt_one, fun i => ?_⟩
    have hi := l i
    have law : Law (1-q i) (q i) :=
      ⟨by linarith only [hi.pv, hi.top], hi.qv, by linarith⟩
    apply move_cut (above hz law (by unfold A B; linarith))
    exact ⟨by linarith only [hi.top], le_rfl, by linarith only [hi.pv, hi.qv], law.top⟩
  have hne : (budgetBox e p q).Nonempty :=
    ⟨_, inBox hstart (by norm_num) (by norm_num)⟩
  have hcont : Continuous (fun z : ℝ × ℝ × ℝ => z.2.2) := by fun_prop
  obtain ⟨⟨r,t,g⟩, hm, hmin⟩ := compactBox.exists_isMinOn hne hcont.continuousOn
  have hlow : 0.000001 ≤ g := hm.1.1.2.2
  have hhigh : g ≤ 2 := hm.1.2.2.2
  refine ⟨r,t,g, ⟨⟨he, hc, hm.2.1, hm.1.2.1⟩, by linarith only [hlow], hm.2.2⟩, ?_⟩
  intro R T G hf hl
  rcases le_total G 2 with hu | hu
  · exact hmin (inBox hf hl hu)
  · exact hhigh.trans hu

/- A single small step works for all rows by finiteness. Taking the largest
   of their improved budgets and the floor still gives a strict improvement. -/
theorem no_lower {Y : Type} [Fintype Y] {e r t g x y : ℝ} {p q : Y → ℝ}
    (h : Smallest e r t g p q) (hg : 0.000001 < g)
    (hz : ∀ᶠ a : ℝ in 𝓝[>] 0, Zone e (r+a*x) (t+a*y))
    (hl : ∀ i, LowerAt e r t g (p i) (q i) x y) : False := by
  classical
  have hrows : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ i, ∃ G : ℝ, G < g ∧
      Cuts e (r+a*x) (t+a*y) G (p i) (q i) :=
    eventually_all.mpr fun i => hz.mp (hl i)
  obtain ⟨a, ha, hstep⟩ := (hz.and hrows).exists
  choose f hf hcuts using hstep
  let budgets := insert (0.000001 : ℝ) (Finset.univ.image f)
  have hbase : (0.000001 : ℝ) ∈ budgets := Finset.mem_insert_self _ _
  obtain ⟨G, hG, hmax⟩ := budgets.exists_max_image id ⟨_, hbase⟩
  have hlo : 0.000001 ≤ G := hmax _ hbase
  have hlt : G < g := by
    rcases Finset.mem_insert.mp hG with rfl | hmem
    · exact hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    exact hf i
  apply (not_le.mpr hlt)
  apply h.2 _ _ G ⟨ha, by linarith only [hlo], ?_⟩ hlo
  intro i u v hu hv huv
  have hi : f i ≤ G := hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f
    (Finset.mem_univ i)))
  exact (hcuts i u v hu hv huv).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hi (Wpos hv huv).le) _)

end Iarn4.Binary
end

/-! ## 17 · Directions -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iarn4.Binary
open Real Filter Topology
variable {e r t g p q U V a b u v : ℝ}

variable {x y : ℝ}

theorem near_le (h : a ≤ b) (h' : a = b → x ≤ y) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, a+s*x ≤ b+s*y := by
  rcases h.lt_or_eq with h|h
  · have ht : Tendsto (fun s : ℝ => b+s*y-(a+s*x)) (𝓝[>] 0) (𝓝 (b-a)) := by
      have c : Continuous (fun s : ℝ => b+s*y-(a+s*x)) := by fun_prop
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    filter_upwards [ht.eventually (lt_mem_nhds (sub_pos.mpr h))] with s hs
    exact (sub_pos.mp hs).le
  · filter_upwards [show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin] with s hs
    exact add_le_add h.le (mul_le_mul_of_nonneg_left (h' h) hs.le)

theorem zone_step (z : Zone e r t) (i : Inward r t x y) (hx : r=e → x ≤ 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, Zone e (r+s*x) (t+s*y) := by
  have h : -t ≤ r := by linarith only [(abs_le.mp z.left).1]
  filter_upwards [near_le (abs_le.mp z.left).2 i.1, near_le h i.2, near_le z.right hx]
    with s hl hr he
  exact ⟨z.lo,z.hi,abs_le.mpr ⟨by linarith only [hr],hl⟩,by simpa using he⟩

theorem dir_of_slope (hs : 0 < S e r)
    (h : (M u v-(1-r/S e r))*x+D u v*y < 0) : Dir e r t x y u v := by
  have h' : (M u v-1)*x+D u v*y < -(r/S e r)*x := by linarith only [h]
  obtain ⟨z,hz,hz'⟩ := exists_between h'
  refine ⟨z,?_,hz⟩
  have eq : S e r * (-(r/S e r)*x) = -(r*x) := by field_simp
  linarith only [mul_lt_mul_of_pos_left hz' hs,eq]

theorem at_origin (z : Zone e r t) (hr : r = 0) (c : Act e r t g p q) :
    Dir e r t 1 0 c.u c.v := by
  have hs : 0 < S e r := by
    unfold S
    rw [hr]
    exact sqrt_pos.mpr (by nlinarith only [z.lo])
  apply dir_of_slope hs
  simpa [hr] using c.small z

theorem upper_end (z : Zone e r t) (hs : S e r = 0) (u v y : ℝ) :
    Dir e r t (-1) y u v := by
  refine ⟨(M u v-1)*(-1)+D u v*y+1,?_,by linarith⟩
  rw [hs,zero_mul,add_zero,mul_neg_one,neg_lt_zero]
  nlinarith only [z.circle,z.r0,z.lo,hs]

theorem nonempty_of_min {Y : Type} [Fintype Y] {p q : Y → ℝ}
    (h : Smallest e r t g p q) (hg : 0.000001 < g)
    (l : ∀ i, Law (p i) (q i)) : ∃ i, ¬ Stable e r t g (p i) (q i) := by
  by_contra! h'
  exact no_lower h hg (zone_step (x:=0) (y:=0) h.1.1 ⟨fun _ => le_rfl,fun _ => by simp⟩
    (fun _ => le_rfl)) fun i => stable_lower (l i) h.1.2.1 (h' i)

end Iarn4.Binary
end

/-! ## 18 · Core -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Iarn4.Binary
open Real Filter Topology
variable {Y : Type} [Fintype Y] {e r t g : ℝ} {p q : Y → ℝ}

theorem min_bound (l : ∀ i, Law (p i) (q i))
    (pairs : ∀ i j, ∃ R T : ℝ, |T| ≤ R ∧ R ≤ e ∧
      Bin e R T (p i) (q i) ∧ Bin e R T (p j) (q j))
    (h : Smallest e r t g p q) (hg : 0.000001 < g) : g < 0.000194 := by
  classical
  have z := h.1.1
  have hpos := h.1.2.1
  let I := {i : Y // ¬ Stable e r t g (p i) (q i)}
  let c : ∀ i : I, Act e r t g (p i.val) (q i.val) :=
    fun i => Classical.choice ((contact_or_good z (l i.val) hpos
      (h.1.2.2 i.val)).resolve_left i.property)
  have no_dir (x y : ℝ) (hin : Inward r t x y) (hx : r=e → x ≤ 0)
      (hd : ∀ i : I, Dir e r t x y (c i).u (c i).v) : False := by
    apply no_lower h hg (zone_step z hin hx)
    intro k
    by_cases hk : Stable e r t g (p k) (q k)
    · exact stable_lower (l k) hpos hk
    · exact active_lower (l k) hpos (c ⟨k,hk⟩) (hd ⟨k,hk⟩)
  have hr : 0 < r := by
    rcases z.r0.eq_or_lt with f|f
    · exact (no_dir 1 0 ⟨fun _ => by norm_num,fun _ => by norm_num⟩
        (fun heq => by linarith only [heq,f,z.lo])
        (fun k => at_origin z f.symm (c k))).elim
    exact f
  have hs : 0 < S e r := by
    rcases (show 0 ≤ S e r from sqrt_nonneg _).eq_or_lt with f|f
    · have hin : Inward r t (-1) (-(t/r)) := by
        constructor
        · intro ht; rw [ht,div_self hr.ne']
        · intro ht; rw [show t = -r by linarith only [ht],neg_div,div_self hr.ne']; norm_num
      exact (no_dir (-1) (-(t/r)) hin (fun _ => by norm_num)
        (fun k => upper_end z f.symm _ _ _)).elim
    exact f
  obtain ⟨i,hi⟩ := nonempty_of_min h hg l
  have hf := (c ⟨i,hi⟩).fpos
  refine endgame (Y:=I) z.lo z.hi hr z.left z.right hs z.circle hpos hf
    (fun k => M (c k).u (c k).v) (fun k => D (c k).u (c k).v)
    (fun k => (c k).u*(c k).v) (fun k => W (c k).u (c k).v/2) ?_ ?_ ?_
  · intro k
    have a := (c k).up
    have b := (c k).vp
    have u := (c k).prod
    exact ⟨((c k).small z).le,mul_pos a b,u,half_pos (Wpos b u),
      by unfold M D; ring,(c k).touch_line,osc a b u⟩
  · intro j k
    obtain ⟨R,T,hT,hR,hj,hk⟩ := pairs j.val k.val
    have z' : Zone e R T := ⟨z.lo,z.hi,hT,hR⟩
    exact ⟨R,T,S e R,hT,z'.circle,(c j).step hj,(c k).step hk⟩
  · rintro ⟨x,y,hin,hxy⟩
    exact no_dir x y hin (fun f => by
      have circ := z.circle
      rw [f] at circ hs
      linarith only [circ,sq_pos_of_pos hs])
      (fun k => dir_of_slope hs (hxy k))

theorem binary_core : BinaryCore := by
  intro Y _ e he hc p q law pairs
  have l : ∀ i, Law (p i) (q i) := fun i => ⟨(law i).1,(law i).2.1,(law i).2.2⟩
  have hc' : e < 1/2 := by
    nlinarith only [hc,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨r,t,g,h⟩ := optimum he hc' l
  have small : g < 0.000194 := by
    rcases le_or_gt g 0.000001 with hg|hg
    · linarith only [hg]
    exact min_bound l pairs h hg
  have z := h.1.1
  have repaired (i : Y) : ∃ U V, Bin e r t U V ∧ Move (p i) (q i) g U V := by
    rcases contact_or_good z (l i) h.1.2.1 (h.1.2.2 i) with ⟨U,V,m,f⟩ | hc
    · exact ⟨U,V,f.bin z (m.law (l i)),m⟩
    · let c := Classical.choice hc
      exact ⟨c.U,c.V,c.fitting z (l i),c.mv⟩
  choose U V hfit hmove using repaired
  exact ⟨r,t,g,U,V,z.left,z.right,small,
    fun i => ⟨hfit i,(hmove i).l,(hmove i).r,(hmove i).cost⟩⟩

end Iarn4.Binary
end

/-! ## 19 · Result -/

/- Public results. Only the physical assumptions and game definitions
   enter the separation statement. The geometric data are derived. -/
set_option autoImplicit false
namespace Iarn4

theorem mean_criterion {Y J : Type} [Fintype J] {e : ℝ} {P Q : Y → J → ℝ}
    (he : 0 ≤ e) (hc : e ≤ Real.sqrt 2 - 1) :
    Physical e P Q ↔ Common e P Q :=
  ⟨necessary_all, sufficient he hc⟩

theorem binary_bound : BinaryBound := from_binary_core Binary.binary_core

theorem finite_separation :
    BinaryBound ∧ TernaryGap ∧ 2 * (0.000194 : ℝ) < 3/6250 :=
  ⟨binary_bound, ternary_gap, by norm_num⟩

theorem no_common : ∃ P Q : Fin 3 → Fin 3 → ℝ,
    Two (11/200) P Q ∧ ¬ Physical (11/200) P Q := by
  obtain ⟨P,Q,h,_,⟨w,S,T,_,low⟩,_⟩ := ternary_gap
  refine ⟨P,Q,h,fun hc => ?_⟩
  have h' := low P Q hc
  rw [sub_self] at h'
  norm_num at h'

end Iarn4

/-! ## 20 · Supremum -/

/-! A direct comparison of suprema. A level z means that one valid game
guarantees an advantage of at least z against every common implementation.
This avoids assuming an optimizer whenever a supremum occurs. -/
set_option autoImplicit false
noncomputable section
namespace Iarn4

def Levels {Y J : Type} [Fintype Y] [Fintype J] (e : ℝ) (P Q : Y → J → ℝ) : Set ℝ :=
  {z | ∃ w S T, Valid w S T ∧ ∀ U V, Physical e U V →
    z ≤ Pay w S T P Q - Pay w S T U V}

def Achievable (e : ℝ) (n : ℕ) : Set ℝ :=
  {z | ∃ (Y : Type) (_ : Fintype Y) (P Q : Y → Fin n → ℝ), Two e P Q ∧ z ∈ Levels e P Q}

def G (n : ℕ) (e : ℝ) : ℝ := sSup (Achievable e n)

variable {Y J : Type} [Fintype Y] [Fintype J]
variable {e : ℝ} {P Q : Y → J → ℝ} {w : Y → ℝ} {S T : Y → J → ℝ}

private theorem rows_bounded (h : Valid w S T)
    (hrow : ∀ i, ∃ r t, Fit e r t (P i) (Q i)) :
    -1 ≤ Pay w S T P Q ∧ Pay w S T P Q ≤ 1 := by
  obtain ⟨hw,h1,hs,ht⟩ := h
  let v := fun i => (∑ j, (S i j * P i j + T i j * Q i j))/2
  have bounds (i : Y) : -1 ≤ v i ∧ v i ≤ 1 := by
    obtain ⟨r,t,hp,hq,p1,q1,_⟩ := hrow i
    have lo := Finset.sum_le_sum (s:=Finset.univ) fun j _ => add_le_add
      (mul_le_mul_of_nonneg_right (abs_le.mp (hs i j)).1 (hp j))
      (mul_le_mul_of_nonneg_right (abs_le.mp (ht i j)).1 (hq j))
    have hi := Finset.sum_le_sum (s:=Finset.univ) fun j _ => add_le_add
      (mul_le_mul_of_nonneg_right (abs_le.mp (hs i j)).2 (hp j))
      (mul_le_mul_of_nonneg_right (abs_le.mp (ht i j)).2 (hq j))
    simp only [neg_one_mul,one_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib,p1,q1] at lo hi
    unfold v
    rw [Finset.sum_add_distrib]
    constructor <;> linarith only [lo,hi]
  have lo := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (bounds i).1 (hw i)
  have hi := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (bounds i).2 (hw i)
  rw [← Finset.sum_mul,h1,one_mul] at lo
  simp only [mul_one,h1] at hi
  exact ⟨lo,hi⟩

theorem achievable_bounded (e : ℝ) (n : ℕ) : BddAbove (Achievable e n) := by
  refine ⟨2,?_⟩
  rintro z ⟨Y,fy,P,Q,h,w,S,T,valid,low⟩
  obtain ⟨i⟩ : Nonempty Y := by
    by_contra h'
    have := not_nonempty_iff.mp h'
    have heq := valid.2.1
    simp at heq
  have upper := (rows_bounded (P:=P) (Q:=Q) (e:=e) valid (fun j => by
    obtain ⟨r,t,_,_,f⟩ := necessary_all (h j j)
    exact ⟨r,t,f true⟩)).2
  have phys : Physical e (fun _ : Y => P i) (fun _ : Y => Q i) := by
    obtain ⟨B,L,d,f,X,Z,E,hm,hp,hs,ha,hb⟩ := h i i
    exact ⟨B,L,d,f,X,Z,fun _ => E true,hm,fun _ => hp true,
      fun _ => hs true,fun _ => ha true,fun _ => hb true⟩
  obtain ⟨r,t,_,_,c⟩ := necessary_all phys
  have lower := (rows_bounded (P:=fun _ : Y => P i) (Q:=fun _ : Y => Q i)
    (e:=e) valid (fun j => ⟨r,t,c j⟩)).1
  linarith only [low _ _ phys,upper,lower]

private theorem zero_level (he : 0 ≤ e) : (0:ℝ) ∈ Achievable e 2 := by
  let P : Unit → Fin 2 → ℝ := fun _ => ![1,0]
  have h0 : Two 0 P P := by
    intro i j
    apply sufficient le_rfl (by
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2])
    refine ⟨0,0,by simp,le_rfl,?_⟩
    intro k
    refine ⟨?_,?_,?_,?_,![1,0],![1,0],?_,?_,?_,?_,?_⟩
    all_goals first | (intro a; fin_cases a <;> norm_num [P]) | norm_num [P,Fin.sum_univ_two]
  have h : Two e P P := by
    intro i j
    obtain ⟨B,L,d,f,X,Z,E,⟨hx,tx,hz,tz,hm,hc⟩,hp,hs,ha,hb⟩ := h0 i j
    exact ⟨B,L,d,f,X,Z,E,⟨hx,tx,hz,tz,hm,by linarith only [he,hc]⟩,hp,hs,ha,hb⟩
  refine ⟨Unit,inferInstance,P,P,h,fun _ => 1,fun _ _ => 0,fun _ _ => 0,?_,?_⟩
  · simp [Valid]
  · intro U V _
    simp [Pay]

theorem binary_sup (he : 0 ≤ e) : G 2 e ≤ 0.000194 := by
  apply csSup_le ⟨0,zero_level he⟩
  rintro z ⟨Y,fy,P,Q,h,w,S,T,v,lo⟩
  obtain ⟨U,V,c,hi⟩ := binary_bound he h
  exact (lo _ _ c).trans (hi w S T v).le

theorem exact_levels :
    ∃ P Q : Fin 3 → Fin 3 → ℝ, Two (11/200) P Q ∧
      IsGreatest (Levels (11/200) P Q) (3/6250) := by
  obtain ⟨P,Q,h,_,test,⟨U,V,c,hc⟩⟩ := ternary_gap
  refine ⟨P,Q,h,test,?_⟩
  rintro z ⟨w,S,T,v,lo⟩
  exact (lo _ _ c).trans (hc w S T v)

theorem ternary_sup : 3/6250 ≤ G 3 (11/200) := by
  obtain ⟨P,Q,h,hg⟩ := exact_levels
  exact le_csSup (achievable_bounded _ _) ⟨Fin 3,inferInstance,P,Q,h,hg.1⟩

/-- The ternary example at the one specified energy beats twice the
binary supremum even if binary strategies may use a different budget. -/
theorem strict_separation (he : 0 ≤ e) : 2 * G 2 e < G 3 (11/200) := by
  linarith only [binary_sup he,ternary_sup]

end Iarn4
end
