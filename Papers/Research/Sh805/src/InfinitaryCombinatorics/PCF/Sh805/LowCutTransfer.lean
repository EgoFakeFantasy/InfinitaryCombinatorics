import InfinitaryCombinatorics.PCF.Sh805.FirstBlockTransfer

/-!
# Below-base rows from any prescribed late scale
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

/-- Each horizontal level reads a distinct positive successor of the
source. Every coordinate, including exceptional ones, is regular and
strictly below its own base. -/
structure LowCutRows (k : Point δ → Cardinal.{u}) (i : Point δ) (R : ℕ)
    (e : ℕ → Point δ) (v : ℕ → Point δ → Cardinal.{u}) : Prop where
  regular : ∀ r j, (v r j).IsRegular
  low : ∀ r j, v r j < k j
  large : ∀ r, ∀ ρ < k i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => ρ < v r j
  actual : ∀ r, HasTrueCofinality (frame (v r) ((Ideal.finiteSet ℕ).pushforward e))
    (length (finStep (k i) (R+r+1)))

/-- For every fixed late scale take all the profiles on that very
scale. No model or ladder change is used. -/
theorem SimultaneousFirstBlock.on_scale (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (n : ℕ)
    {s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1))}
    (p : RowScale ((Ideal.finiteSet ℕ).pushforward e) s) :
    ∃ v, LowCutRows k i R e v ∧ ∀ r, ∃ z g,
      Order.cof (Iio z) = finStep (k i) (R+r+1) ∧
      ScaleCut ((Ideal.finiteSet ℕ).pushforward e) s z g ∧ v r = fun j => (g j).cof := by
  classical
  have h (r : ℕ) := (w.cuts _ (Ideal.finiteSet_isProper.pushforward e)
    (fun _ h => h) n (R+r) (Nat.le_add_right _ _)).profiles s p
  choose z hz using fun r => stationary_meets_club (h r) IsClub.univ
  choose g hg using fun r => (hz r).1.2
  exact ⟨fun r j => (g r j).cof,⟨fun r j => ((hg r).2.1 j).1,
    fun r j => ((hg r).2.1 j).2,fun r => (hg r).2.2.1,fun r => (hg r).2.2.2⟩,
    fun r => ⟨z r,g r,(hz r).1.1,(hg r).1,rfl⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# One progressive ambient set for the chosen low profiles
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

/-- An auxiliary array for a *single* system of generators. The
extra row at i supplies the true horizontal readings as labels. -/
structure LowCutAtlas (k : Point δ → Cardinal.{u}) (i : Point δ) (R : ℕ)
    (e : ℕ → Point δ) (v : ℕ → Point δ → Cardinal.{u})
    (A : Point δ × ℕ → Cardinal.{u}) : Prop where
  regular : ∀ x, (A x).IsRegular
  prog : ∀ x, #(Point δ × ℕ) < A x
  size : ∀ x, #(Point δ) < A x
  agree : ∀ r, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => v r j = A (j,r)
  anchor : ∀ r, A (i,r) = finStep (k i) (R+r+1)

theorem LowCutRows.atlas (w : LowCutRows k i R e v)
    (hu : ℵ₀ < δ) (hk : δ < k i) (he : ∀ m, e m < i) :
    ∃ A, LowCutAtlas k i R e v A := by
  classical
  let A (x : Point δ × ℕ) :=
    if x.1 = i then finStep (k i) (R+x.2+1) else max (Order.succ δ) (v x.2 x.1)
  have hr (x) : (A x).IsRegular ∧ δ < A x := by
    unfold A
    split
    · exact ⟨finStep_regular (hu.trans hk).le _,hk.trans (lt_finStep_succ _ _)⟩
    refine ⟨?_,(Order.lt_succ δ).trans_le (le_max_left _ _)⟩
    rcases le_total (Order.succ δ) (v x.2 x.1) with h|h
    · rw [max_eq_right h]
      exact w.regular _ _
    rw [max_eq_left h]
    exact isRegular_succ hu.le
  have hi : #(Point δ) = δ := mk_ord_toType _
  have hp : #(Point δ × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,hi]
    exact (mul_le_mul' le_rfl hu.le).trans_eq (mul_eq_self hu.le)
  refine ⟨A,fun x => (hr x).1,fun x => hp.trans_lt (hr x).2,
    fun x => hi.trans_lt (hr x).2,?_,fun r => if_pos rfl⟩
  intro r
  let J := (Ideal.finiteSet ℕ).pushforward e
  have hx : J.Eventually fun j => j < i := (Ideal.finiteSet ℕ).eventually_of_forall he
  apply J.eventually_mono (J.eventually_and hx (w.large r _ hk))
  intro j hj
  simp only [A,if_neg hj.1.ne,max_eq_right (Order.succ_le_of_lt hj.2)]

end InfinitaryCombinatorics.PCF

/-!
# One finite screen at each source successor
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

/-- The auxiliary labels are used only at (i,r); the final diagonal
will take the original cofinalities v r j themselves. -/
def LowCutPass (k : Point δ → Cardinal.{u}) (i : Point δ) (e : ℕ → Point δ)
    (v : ℕ → Point δ → Cardinal.{u}) (A : Point δ × ℕ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (r : ℕ) (j : Point δ) : Prop :=
  v r j = A (j,r) ∧ k (e r) < v r j ∧
  ((i,r) ∈ B (horizontalRow k 0 i) → (j,r) ∈ B (horizontalRow k 0 i)) ∧
  ∀ q < r, (j,r) ∉ B (finStep (k i) (q+1))

theorem LowCutRows.pass (w : LowCutRows k i R e v) (y : LowCutAtlas k i R e v A)
    (hB : JechSystem A B) (he : ∀ r, k (e r) < k i) (r : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually (LowCutPass k i e v A B r) := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  have hj : J.IsProper := Ideal.finiteSet_isProper.pushforward _
  have ht := tcf_of_eventual_eq (w.regular r) (fun j => y.regular (j,r))
    hj (true_length_regular (w.regular r) hj (w.actual r)) (y.agree r) (w.actual r)
  have hw := (hB.readout_iff y.regular y.prog y.size hj (fun j => (j,r))).mp ht
  have hc (s : ℕ) (hs : s ≤ r) :
      J.Eventually fun j => ∀ q < s, (j,r) ∉ B (finStep (k i) (q+1)) := by
    induction s with
    | zero => exact J.eventually_of_forall fun _ q hq => (Nat.not_lt_zero q hq).elim
    | succ m ih =>
      have hl := hw.2 _ (finStep_strictMono (k i)
        (show m+1 < R+r+1 by omega))
      apply J.eventually_mono (J.eventually_and (ih (by omega)) hl)
      intro j h q hq
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with h'|rfl
      · exact h.1 q h'
      exact h.2
  apply J.eventually_mono (J.eventually_and (y.agree r)
    (J.eventually_and (w.large r _ (he _)) (J.eventually_and hw.1 (hc _ le_rfl))))
  rintro j ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨h₁,h₂,fun h => hB.transitive _ (i,r) h ?_,h₄⟩
  rw [y.anchor]
  exact h₃

end InfinitaryCombinatorics.PCF

/-!
# The terminal screen at a countable source
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

theorem LowCutAtlas.accept (y : LowCutAtlas k i R e v A)
    (hB : JechSystem A B) (hk : ℵ₀ ≤ k i)
    (hp : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i))) :
    ∃ r, ∀ n ≥ r, (i,n) ∈ B (horizontalRow k 0 i) := by
  obtain ⟨ξ,hξ,h⟩ := (hB.generates _).tail_of_minimal_pp
    (omegaStep_singular hk) y.regular y.prog hp
  obtain ⟨r,hr⟩ := below_omegaStep hξ
  refine ⟨r,fun n hn => h (i,n) ?_ ?_⟩
  · rw [y.anchor]
    exact hr.trans_le ((finStep_strictMono _).monotone (by omega))
  rw [y.anchor]
  exact finStep_lt_omegaStep _ _

theorem LowCutAtlas.reject (y : LowCutAtlas k i R e v A)
    (hB : JechSystem A B) (hk : ℵ₀ ≤ k i) (hi : (k i).IsSingular)
    (hc : ∀ ρ < k i, ∃ m, ∀ n ≥ m, ρ < k (e n))
    (hg : HeightDiverges K g) (ht : K.Eventually fun j => LowCutPass k i e v A B (g j) j)
    (hν : ν < horizontalRow k 0 i) :
    K.Eventually fun j => (j,g j) ∉ B ν := by
  by_cases hx : Possible A ν
  · have hr := hx.1
    have hl := (Order.lt_succ_iff.mp
      (show ν < Order.succ (omegaStep (k i)) from hν)).lt_of_ne
      (fun h => (omegaStep_singular hk).not_isRegular (h ▸ hr))
    rcases lt_trichotomy ν (k i) with hv|hv|hv
    · obtain ⟨m,hm⟩ := hc _ hv
      apply K.eventually_mono (K.eventually_and (hg m) ht)
      intro j h hh
      have h' := (hm _ h.1.le).trans h.2.2.1
      exact h'.not_ge (h.2.1.trans_le ((hB.generates ν).le y.regular hh))
    · exact (hi.not_isRegular (hv ▸ hr)).elim
    obtain ⟨l,hl⟩ := below_omegaStep hl
    obtain ⟨q,hq⟩ := mem_finStep_interval hv hl.le
    rw [hq]
    exact K.eventually_mono (K.eventually_and ht (hg q.val)) fun _ h => h.1.2.2.2 _ h.2
  rw [hB.empty _ hx]
  exact K.eventually_of_forall fun _ h => h

end InfinitaryCombinatorics.PCF

/-!
# The same source terminal for every sufficiently slow escape
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

/-- The conclusion refers to the original profile entries, not to the
auxiliary progressive labels or to an independently found product. -/
def LowCutSweep (k : Point δ → Cardinal.{u}) (i : Point δ) (e : ℕ → Point δ)
    (v : ℕ → Point δ → Cardinal.{u}) (H : Point δ → ℕ) : Prop :=
  HeightDiverges ((Ideal.finiteSet ℕ).pushforward e) H ∧
    ∀ K : Ideal (Point δ), K.IsProper → ((Ideal.finiteSet ℕ).pushforward e).Le K →
      ∀ g, HeightDiverges K g → (K.Eventually fun j => g j ≤ H j) →
      (K.Eventually fun j => k (e (g j)) < v (g j) j) ∧
      HasTrueCofinality (frame (fun j => v (g j) j) K) (length (horizontalRow k 0 i))

theorem LowCutRows.sweep (w : LowCutRows k i R e v)
    (hu : ℵ₀ < δ) (hk : δ < k i) (hi : (k i).IsSingular)
    (hm : StrictMono k) (he : StrictMono e) (hl : ∀ m, e m < i)
    (hc : ∀ ρ < k i, ∃ m, ∀ n ≥ m, ρ < k (e n))
    (hp : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i))) :
    ∃ H, LowCutSweep k i e v H := by
  obtain ⟨A,y⟩ := w.atlas hu hk hl
  obtain ⟨B,hB⟩ := jech_9_5 y.regular y.prog
  obtain ⟨H,hH,hco⟩ := ladder_screen_ceiling he.injective
    (w.pass y hB (fun r => hm (hl r)))
  obtain ⟨r,hr⟩ := y.accept hB (hu.trans hk).le hp
  refine ⟨H,hH,?_⟩
  intro K hj hf g hg hle
  have ht : K.Eventually fun j => LowCutPass k i e v A B (g j) j :=
    K.eventually_mono (K.eventually_and (hf _ hco) hle) fun _ h => h.1 _ h.2
  have htcf := (hB.readout_iff y.regular y.prog y.size hj (fun j => (j,g j))).mpr
    ⟨K.eventually_mono (K.eventually_and ht (hg r))
      (fun _ h => h.1.2.2.1 (hr _ h.2.le)),
      fun _ h => y.reject hB (hu.trans hk).le hi hc hg ht h⟩
  refine ⟨K.eventually_mono ht (fun _ h => h.2.1),?_⟩
  exact tcf_of_eventual_eq (fun j => y.regular (j,g j))
    (fun j => w.regular (g j) j) hj (true_length_regular (fun j => y.regular (j,g j)) hj htcf)
      (K.eventually_mono ht (fun _ h => h.1.symm)) htcf

end InfinitaryCombinatorics.PCF

/-!
# Diagonal realization of the source terminal on an earlier scale
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

theorem LowCutSweep.on_ladder (p : LowCutSweep k i e v H) :
    HasTrueCofinality (frame (fun j => v (H j) j) ((Ideal.finiteSet ℕ).pushforward e))
      (length (horizontalRow k 0 i)) :=
  (p.2 _ (Ideal.finiteSet_isProper.pushforward _) (fun _ h => h) H p.1
    (((Ideal.finiteSet ℕ).pushforward e).eventually_of_forall fun _ => le_rfl)).2

/-- For any preassigned scale of any late row from the stationary
first-block theorem, take actual proper cuts. Then the source
terminal is a diagonal of their low cofinalities, with all slow
escapes working uniformly over every proper extension. -/
theorem SimultaneousFirstBlock.low_diagonal
    (w : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (n : ℕ)
    {s : Point (c (n+1)) → Section (fun j => finStep (k j) (a+n+1))}
    (p : RowScale ((Ideal.finiteSet ℕ).pushforward e) s) :
    ∃ v H, LowCutRows k i R e v ∧ LowCutSweep k i e v H ∧
      ∀ r, ∃ z g, Order.cof (Iio z) = finStep (k i) (R+r+1) ∧
      ScaleCut ((Ideal.finiteSet ℕ).pushforward e) s z g ∧ v r = fun j => (g j).cof := by
  obtain ⟨v,hv,hcut⟩ := w.on_scale n p
  obtain ⟨V,hV,_⟩ := w.screen.read (n := 0) (m := 1) (fun _ => rfl)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hV.strict_limit)
  have hsing := h.continuous.singular h.strict hlim h.uncountable (h.large i)
  have hc (ρ) (hρ : ρ < k i) : ∃ m, ∀ l ≥ m, ρ < k (e l) := by
    obtain ⟨j,hj,hj'⟩ := h.continuous i hlim _ hρ
    obtain ⟨m,hm⟩ := ladder_test_tail (w.finalSeg j hj)
    exact ⟨m,fun _ hl => hj'.trans (h.strict (hm _ hl))⟩
  obtain ⟨H,hH⟩ := hv.sweep h.uncountable (h.large i) hsing h.strict w.increasing
    (fun m => (w.sites m).2) hc (h.vertical i)
  exact ⟨v,H,hv,hH,hcut⟩

end InfinitaryCombinatorics.PCF
