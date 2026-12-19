import InfinitaryCombinatorics.PCF.Sh805.EscapingOwners

/-!
# Uniform control of every row of a capped table
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X I : Type u} {D : Ideal X} {Z : X → ℕ}
  {τ : Cardinal.{u}} {a : X → Cardinal.{u}}

/-- A fixed-row test and its diagonal version for every escaping choice
on every extension imply simultaneous tests all the way up to the cap. -/
theorem capped_saturation {P : ℕ → X → Prop}
    (h : ∀ n, D.Eventually (P n))
    (hs : ∀ V : Ideal X, V.IsUltrafilterDual → D.Le V → ∀ g, HeightDiverges V g →
      (V.Eventually fun x => g x ≤ Z x) → V.Eventually fun x => P (g x) x) :
    D.Eventually fun x => ∀ n ≤ Z x, P n x := by
  classical
  by_contra hn
  let B := {x | ¬ ∀ n ≤ Z x, P n x}
  obtain ⟨V,hv,hd,hb⟩ := (SetIdeal.positive_iff_ultra D B).mp hn
  have ht (x : X) (hx : x ∈ B) : ∃ n, n ≤ Z x ∧ ¬ P n x := by
    by_contra! h'
    exact hx h'
  choose! g hg using ht
  have hy : V.Eventually fun x => g x ≤ Z x ∧ ¬ P (g x) x :=
    V.eventually_mono hb hg
  have hm (m : ℕ) : D.Eventually fun x => ∀ r ≤ m, P r x := by
    induction m with
    | zero =>
      exact D.eventually_mono (h 0) fun x hx r hr =>
        (Nat.eq_zero_of_le_zero hr).symm ▸ hx
    | succ m ih =>
      apply D.eventually_mono (D.eventually_and ih (h (m+1)))
      intro x hx r hr
      rcases lt_or_eq_of_le hr with hl|rfl
      · exact hx.1 _ (Nat.le_of_lt_succ hl)
      exact hx.2
  have he : HeightDiverges V g := by
    intro m
    exact V.eventually_mono (V.eventually_and hy (show V.Eventually fun x => ∀ r ≤ m, P r x from hd _ (hm m)))
      fun _ hx => lt_of_not_ge fun h' => hx.1.2 (hx.2 _ h')
  exact hv.1.not_eventually_false (V.eventually_mono (V.eventually_and hy
    (hs V hv hd g he (V.eventually_mono hy fun _ h' => h'.1))) fun _ hp => hp.1.2 hp.2)

end InfinitaryCombinatorics.PCF

/-!
# All low rows escape every chosen owner floor at once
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}

theorem LowCutLayer.capped_floor {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
    (p : LowCutLayer k S i R e y A) (hg : StrictMono k) (m : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun l =>
      ∀ r ≤ A l + 1, k (e m) < cutProfile y A r l := by
  let D := (Ideal.finiteSet ℕ).pushforward e
  have ha : D.Eventually fun l => ∀ r ≤ A l, k (e (max m r)) < y r l := by
    apply capped_saturation (Z := A) (P := fun r l => k (e (max m r)) < y r l)
    · exact fun r => p.rows.large r _ (hg (p.sites (max m r)).2)
    intro V hv hd g hdv hbd
    apply V.eventually_mono (V.eventually_and (hdv m)
      (p.sweep.2 _ hv.1 hd g hdv hbd).1)
    intro l h'
    rw [max_eq_right h'.1.le]
    exact h'.2
  apply D.eventually_mono ha
  intro l hl r hr
  have ht (n) (hn : n ≤ A l) : k (e m) < y n l :=
    (hg.monotone (p.increasing.monotone (le_max_left m n))).trans_lt (hl _ hn)
  cases r with
  | zero => exact ht _ le_rfl
  | succ n => exact ht n (Nat.le_of_succ_le_succ hr)

/-- There is no dependence on a preselected inner height. -/
theorem LowCutAssembly.owner_floor (z : LowCutAssembly k S i R e x v H q)
    (hg : StrictMono k) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (M : Point δ → ℕ) :
    (K.fubini (innerCutLaw x)).Eventually fun l =>
      ∀ r ≤ H (q l) l + 1, k (x (q l) (M (q l))) < cutProfile (v (q l)) (H (q l)) r l := by
  have hm : K.Eventually (· ∈ (range e)) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  apply K.eventually_mono hm
  intro j hj
  apply (innerCutLaw x j).eventually_mono ((innerCutLaw x j).eventually_and
    (z.cells j hj) ((z.layers j hj).capped_floor hg (M j)))
  intro l hl
  rw [hl.1.1]
  exact hl.2

end InfinitaryCombinatorics.PCF

/-!
# True cofinality reflected from extensions for almost progressive products
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X I : Type u} {D : Ideal X} {Z : X → ℕ}
  {τ : Cardinal.{u}} {a : X → Cardinal.{u}}

/-- Reflection only needs progressivity on a large set. The conclusion is
about the original factors, not a modification on exceptional sites. -/
theorem tcf_iff_on_extensions (hr : ∀ x, (a x).IsRegular)
    (hp : D.Eventually fun x => #X < a x) (hd : D.IsProper) :
    HasTrueCofinality (frame a D) (length τ) ↔
      ∀ V : Ideal X, V.IsUltrafilterDual → D.Le V →
        HasTrueCofinality (frame a V) (length τ) := by
  classical
  constructor
  · intro h V hv hle
    have hr' := true_length_regular hr hd h
    obtain ⟨s,hs,hco⟩ := (tcf_iff_strict_sequence hr hd hr').mp h
    apply (tcf_iff_strict_sequence hr hv.1 hr').mpr
    refine ⟨s,fun _ _ h' => hle _ (hs h'),fun f => ?_⟩
    obtain ⟨i,hi⟩ := hco f
    exact ⟨i,hle _ hi⟩
  intro h
  obtain ⟨x,hx⟩ : ∃ x, #X < a x := by
    by_contra! hh
    exact hd.not_eventually_false (D.eventually_mono hp fun x h' => h'.not_ge (hh x))
  let b (y : X) := if #X < a y then a y else a x
  have hb (y) : (b y).IsRegular := by
    dsimp [b]
    split
    · exact hr y
    exact hr x
  have hpb (y) : #X < b y := by
    dsimp [b]
    split
    · assumption
    exact hx
  have he : D.Eventually fun y => b y = a y :=
    D.eventually_mono hp fun _ hy => if_pos hy
  have ht : HasTrueCofinality (frame b D) (length τ) := by
    apply tcf_of_all_extensions hb hpb hd
    intro V hv hle
    have t := h V hv hle
    exact tcf_of_eventual_eq hr hb hv.1 (true_length_regular hr hv.1 t)
      (hle _ (D.eventually_mono he fun _ h' => h'.symm)) t
  exact tcf_of_eventual_eq hb hr hd (true_length_regular hb hd ht) he ht

end InfinitaryCombinatorics.PCF

/-!
# All capped selectors retain the exact proper ideal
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}

theorem LowCutAssembly.proper_capped_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => h l ≤ H (q l) l + 1) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) := by
  have ha (l) : (widthAssigned k R (q l,h l)).IsRegular :=
    rowArray_regular hr.aleph (q l,aboveSlot R (h l) (q l))
  have hb (l) : (widthProfile v H q h l).IsRegular :=
    ((z.layers (q l) (z.addr l)).bound (h l) l).1
  have hpa : U.Eventually fun l => #(Point δ) < widthAssigned k R (q l,h l) :=
    U.eventually_of_forall fun l =>
      (hr.size _).trans (base_lt_horizontalRow k (aboveSlot R (h l) (q l)) (q l))
  have hpb : U.Eventually fun l => #(Point δ) < widthProfile v H q h l := by
    have hm := z.owner_floor hr.strict he (fun _ => 0)
    exact U.eventually_mono (U.eventually_and hz
      (show U.Eventually fun l => ∀ r ≤ H (q l) l + 1,
          k (x (q l) 0) < cutProfile (v (q l)) (H (q l)) r l from hle _ hm))
      fun _ hh => (hr.size _).trans (hh.2 _ hh.1)
  refine (tcf_iff_on_extensions ha hpa hu).trans
    (Iff.trans ?_ (tcf_iff_on_extensions hb hpb hu).symm)
  exact forall_congr' fun V => forall_congr' fun hv => forall_congr' fun hv' =>
    z.capped_iff hr hj he hv (fun _ h' => hv' _ (hle _ h')) (hv' _ hz)

end InfinitaryCombinatorics.PCF

/-!
# One colouring fixed before the two-axis ideal is chosen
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}

noncomputable section

/-- Cap a repeated pairing code, using the inverse of the owner's
actual ladder at the inner site. -/
def ownerColour (x : Point δ → ℕ → Point δ) (H : Point δ → Point δ → ℕ)
    (q : Point δ → Point δ) (l : Point δ) : ℕ :=
  min (Nat.unpair (Function.invFun (x (q l)) l)).1 (H (q l) l + 1)

end

def ownerSlice (x : Point δ → ℕ → Point δ) (p : Point δ × ℕ) : Ideal (Point δ) :=
  (Ideal.finiteSet ℕ).pushforward fun m => x p.1 (Nat.pair p.2 m)

theorem ownerSlice_le (x : Point δ → ℕ → Point δ) (p : Point δ × ℕ) :
    (innerCutLaw x p.1).Le (ownerSlice x p) := by
  have ht : Function.Injective (Nat.pair p.2) := by
    intro m n he
    simpa only [Nat.unpair_pair,Prod.mk.injEq,true_and] using congrArg Nat.unpair he
  intro A hA
  have hfin : {m | A (x p.1 m)}.Finite := hA
  have hf : ((Nat.pair p.2) ⁻¹' {m | A (x p.1 m)}).Finite := hfin.preimage ht.injOn
  exact hf

theorem LowCutAssembly.colour (z : LowCutAssembly k S i R e x v H q)
    (j) (hj : j ∈ range e) (r : ℕ) :
    (ownerSlice x (j,r)).Eventually fun l => (q l,ownerColour x H q l) = (j,r) := by
  have y := z.layers j hj
  have hat : (innerCutLaw x j).Eventually fun l => q l = j ∧ r < H j l :=
    (innerCutLaw x j).eventually_and
      ((innerCutLaw x j).eventually_mono (z.cells j hj) (fun _ h' => h'.1))
      (y.sweep.1 r)
  have ht : (ownerSlice x (j,r)).Eventually fun l => q l = j ∧ r < H j l :=
    ownerSlice_le _ _ _ hat
  apply (Ideal.finiteSet ℕ).eventually_mono
    (show (Ideal.finiteSet ℕ).Eventually fun m =>
      q (x j (Nat.pair r m)) = j ∧ r < H j (x j (Nat.pair r m)) from ht)
  intro m hm
  change (q (x j (Nat.pair r m)),ownerColour x H q (x j (Nat.pair r m))) = (j,r)
  unfold ownerColour
  rw [hm.1,Function.leftInverse_invFun y.increasing.injective _,Nat.unpair_pair]
  exact congrArg (fun n => (j,n)) (min_eq_left (hm.2.le.trans (Nat.le_succ _)))

end InfinitaryCombinatorics.PCF

/-!
# Every allowed two-axis law has an exact lift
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}

/-- The paired projection constraint is literal equality of ideals.
We impose no independence between the two axes. -/
theorem LowCutAssembly.colour_lift (z : LowCutAssembly k S i R e x v H q)
    (hp : P.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le (P.pushforward Prod.fst)) :
    (P.fubini (ownerSlice x)).IsProper ∧
    ((P.pushforward Prod.fst).fubini (innerCutLaw x)).Le (P.fubini (ownerSlice x)) ∧
    (P.fubini (ownerSlice x)).pushforward (fun l => (q l,ownerColour x H q l)) = P := by
  have hl : (P.pushforward Prod.fst).Eventually (· ∈ (range e)) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  have w : SplitLaw P (ownerSlice x) {p | p.1 ∈ range e}
      (fun l => (q l,ownerColour x H q l)) :=
    ⟨hp,hl,
      fun _ _ => Ideal.finiteSet_isProper.pushforward _,
      fun p h' => z.colour p.1 h' p.2⟩
  refine ⟨w.proper_flat,?_,w.project⟩
  intro A hA
  change P.Eventually fun p => (ownerSlice x p).Small A
  exact P.eventually_mono
    (show P.Eventually fun p => (innerCutLaw x p.1).Small A from hA)
    fun p h' => ownerSlice_le x p A h'

end InfinitaryCombinatorics.PCF

/-!
# Read assigned heights via the literal paired projection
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}

theorem CutRowData.paired_iff (hr : CutRowData k μ G C)
    (hu : U.IsProper) (q : Point δ → Point δ) (h : Point δ → ℕ) :
    HasTrueCofinality (frame (widthAssigned k R)
      (U.pushforward fun l => (q l,h l))) (length τ) ↔
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) := by
  let p (l) := (q l,h l)
  let r (a : Point δ × ℕ) := (a.1,aboveSlot R a.2 a.1)
  have ha := rowArray_regular hr.aleph
  have hp := rowArray_progressive hr.aleph hr.size
  have hi (y : Point δ × ℕ) : #(Point δ) < rowArray k y :=
    (hr.size y.1).trans (base_lt_horizontalRow k _ _)
  exact (hr.system.readout_iff ha hp hp (hu.pushforward p) r).trans
    (hr.system.readout_iff ha hp hi hu (r ∘ p)).symm

end InfinitaryCombinatorics.PCF

/-!
# One and the same low table for every original two-axis input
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}

/-- The low reader is fixed before choosing P. The projected equality
holds for all proper P and the cofinality equivalence also holds for
every proper lift extending the flattened law, not just a chosen sum. -/
theorem LowCutAssembly.paired_tcf (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hp : P.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le (P.pushforward Prod.fst))
    (hu : U.IsProper)
    (hle : ((P.pushforward Prod.fst).fubini (innerCutLaw x)).Le U)
    (hq : U.pushforward (fun l => (q l,ownerColour x H q l)) = P) :
    HasTrueCofinality (frame (widthAssigned k R) P) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q (ownerColour x H q)) U) (length τ) := by
  have h' := hr.paired_iff (τ := τ) (R := R) hu q (ownerColour x H q)
  rw [hq] at h'
  exact h'.trans (z.proper_capped_iff hr (hp.pushforward _) he hu hle
    (U.eventually_of_forall fun _ => min_le_right _ _))

end InfinitaryCombinatorics.PCF

/-!
# One low reader reflects the exact spectrum in every prescribed outer cone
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}

/-- At every prescribed outer ideal the spectrum is not merely included
in the spectrum of the low table: the projected law reads back every
value, even if the deciding laws are not dual to ultrafilters. -/
theorem LowCutAssembly.reader_spectrum (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    (∃ P : Ideal (Point δ × ℕ), P.IsProper ∧ K.Le (P.pushforward Prod.fst) ∧
      HasTrueCofinality (frame (widthAssigned k R) P) (length τ)) ↔
    (∃ U : Ideal (Point δ), U.IsProper ∧ (K.fubini (innerCutLaw x)).Le U ∧
      HasTrueCofinality (frame (widthProfile v H q (ownerColour x H q)) U)
        (length τ)) := by
  let a := ownerColour x H q
  constructor
  · rintro ⟨V,hv,hv',ht⟩
    have he' : ((Ideal.finiteSet ℕ).pushforward e).Le (V.pushforward Prod.fst) :=
      fun A h' => hv' A (he A h')
    obtain ⟨hu,hle,hq⟩ := z.colour_lift hv he'
    exact ⟨V.fubini (ownerSlice x),hu,fun A h' => hle A (hv' _ h'),
      (z.paired_tcf hr hv he' hu hle hq).mp ht⟩
  rintro ⟨U,hu,hle,ht⟩
  have hh := z.proper_capped_iff (h := a) (τ := τ) hr hj he hu hle
    (U.eventually_of_forall fun _ => min_le_right _ _)
  exact ⟨U.pushforward (fun l => (q l,a l)),hu.pushforward _,
    (z.split hj he).project_le hle, (hr.paired_iff hu q a).mpr (hh.mpr ht)⟩

end InfinitaryCombinatorics.PCF

/-!
# Universal strict lowering of a whole two-axis true-cofinality problem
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
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}

theorem LowCutAssembly.universal_reader (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) :
    ∃ d : Point δ → Cardinal.{u}, (∀ l, (d l).IsRegular ∧ d l < k l) ∧
    ∀ P : Ideal (Point δ × ℕ), P.IsProper →
      ((Ideal.finiteSet ℕ).pushforward e).Le (P.pushforward Prod.fst) →
      ∃ U : Ideal (Point δ), U.IsProper ∧
        ((P.pushforward Prod.fst).fubini (innerCutLaw x)).Le U ∧
        U.pushforward (fun l => (q l,ownerColour x H q l)) = P ∧
        U.Eventually (· ∈ ((S ∩ Iio i) \ range e : Set (Point δ))) ∧
        (∀ l < i, U.Eventually fun j => l < j) ∧
        (∀ m : Point δ → ℕ, U.Eventually fun l => k (x (q l) (m (q l))) < d l) ∧
        (∀ τ : Cardinal.{u}, HasTrueCofinality (frame (widthAssigned k R) P) (length τ) ↔
          HasTrueCofinality (frame d U) (length τ)) := by
  let a := ownerColour x H q
  refine ⟨widthProfile v H q a,fun l => (z.layers _ (z.addr l)).bound (a l) l,?_⟩
  intro V hv he
  obtain ⟨hu,hle,hq⟩ := z.colour_lift hv he
  obtain ⟨ha,hf⟩ := z.support he
  refine ⟨V.fubini (ownerSlice x),hu,hle,hq,hle _ ha,
    fun l hl => hle _ (hf l hl),?_,fun _ => z.paired_tcf hr hv he hu hle hq⟩
  intro m
  exact hle _ (((V.pushforward Prod.fst).fubini (innerCutLaw x)).eventually_mono
    (z.owner_floor hr.strict he m) fun l h' => h' (a l) (min_le_right _ _))

end InfinitaryCombinatorics.PCF
