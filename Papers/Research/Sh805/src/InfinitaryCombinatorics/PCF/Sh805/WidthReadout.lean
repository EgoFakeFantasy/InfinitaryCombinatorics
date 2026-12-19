import InfinitaryCombinatorics.PCF.Sh805.LowCutOuter

/-!
# Selecting each inner height separately, with variable finite width
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {M : I → ℕ} {τ : Cardinal.{u}}
  {A : I × ℕ → Cardinal.{u}} {B : ℕ → X → Cardinal.{u}}
  {s : ∀ i r, Point (A (i,r)) → Section (B r)}

/-- hwidth is one finite bound *per outer site*. It does not give
a graph on those sites; even within a fibre the selector can vary. -/
theorem SplitLaw.width_test (w : SplitLaw J D E π)
    (hle : (J.fubini D).Le U) (hwidth : U.Eventually fun x => g x ≤ M (π x))
    {P : I → ℕ → X → Prop} (h : ∀ i ∈ E, ∀ r, (D i).Eventually (P i r)) :
    U.Eventually fun x => P (π x) (g x) x := by
  have ho (i) (hi : i ∈ E) (m : ℕ) : (D i).Eventually fun x => ∀ r ≤ m, P i r x := by
    induction m with
    | zero =>
      exact (D i).eventually_mono (h i hi 0) fun _ hx r hr =>
        (Nat.eq_zero_of_le_zero hr).symm ▸ hx
    | succ m ih =>
      apply (D i).eventually_mono ((D i).eventually_and ih (h i hi (m+1)))
      intro x hx r hr
      rcases lt_or_eq_of_le hr with hl|rfl
      · exact hx.1 _ (Nat.le_of_lt_succ hl)
      exact hx.2
  have hp : (J.fubini D).Eventually fun x => ∀ r ≤ M (π x), P (π x) r x := by
    apply J.eventually_mono w.large
    intro i hi
    apply (D i).eventually_mono ((D i).eventually_and (w.cells i hi) (ho i hi (M i)))
    intro x hx
    rw [hx.1]
    exact hx.2
  exact U.eventually_mono (U.eventually_and (hle _ hp) hwidth) fun _ h => h.1 _ h.2

theorem RowScale.sign_iff {a : X → Cardinal.{u}} {f : Point τ → Section a}
    (p : RowScale U f) (y z : Point τ) :
    U.Eventually fun x => (y < z ↔ f y x < f z x) := by
  rcases lt_trichotomy y z with h|h|h
  · exact U.eventually_mono (p.inc h) fun _ h' => iff_of_true h h'
  · subst z
    exact U.eventually_of_forall fun _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
  exact U.eventually_mono (p.inc h) fun _ h' => iff_of_false (not_lt_of_ge h.le) (not_lt_of_ge h'.le)

end InfinitaryCombinatorics.PCF

/-!
# Preservation and reflection of the strict order on varying cells
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {M : I → ℕ} {τ : Cardinal.{u}}
  {A : I × ℕ → Cardinal.{u}} {B : ℕ → X → Cardinal.{u}}
  {s : ∀ i r, Point (A (i,r)) → Section (B r)}

def widthImage (π : X → I) (g : X → ℕ)
    (s : ∀ i r, Point (A (i,r)) → Section (B r)) (y : Section A) :
    Section (fun x => B (g x) x) :=
  fun x => s (π x) (g x) (y (π x,g x)) x

theorem SplitLaw.width_strict (w : SplitLaw J D E π)
    (hle : (J.fubini D).Le U) (hwidth : U.Eventually fun x => g x ≤ M (π x))
    (hs : ∀ i r, i ∈ E → RowScale (D i) (s i r)) (y z : Section A) :
    ((U.pushforward fun x => (π x,g x)).Eventually fun p => y p < z p) ↔
      U.Eventually fun x => widthImage π g s y x < widthImage π g s z x := by
  have hp := w.width_test hle hwidth
    (P := fun i r x => y (i,r) < z (i,r) ↔ s i r (y (i,r)) x < s i r (z (i,r)) x)
    (fun i hi r => (hs i r hi).sign_iff _ _)
  exact ⟨fun h => U.eventually_mono (U.eventually_and hp h) fun _ h => h.1.mp h.2,
    fun h => U.eventually_mono (U.eventually_and hp h) fun _ h => h.1.mpr h.2⟩

end InfinitaryCombinatorics.PCF

/-!
# Cofinal image without selecting a representative in each fibre
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {M : I → ℕ} {τ : Cardinal.{u}}
  {A : I × ℕ → Cardinal.{u}} {B : ℕ → X → Cardinal.{u}}
  {s : ∀ i r, Point (A (i,r)) → Section (B r)}

theorem SplitLaw.width_cofinal (w : SplitLaw J D E π)
    (hle : (J.fubini D).Le U) (hwidth : U.Eventually fun x => g x ≤ M (π x))
    (ha : ∀ p, (A p).IsRegular) (hb : ∀ r x, (B r x).IsRegular)
    (hs : ∀ i r, i ∈ E → RowScale (D i) (s i r))
    (z : Section (fun x => B (g x) x)) :
    ∃ y : Section A, U.Eventually fun x => z x < widthImage π g s y x := by
  classical
  let piece (r : ℕ) : Section (B r) := fun x =>
    if h : g x = r then h ▸ z x else Classical.choice (point_nonempty (hb r x))
  have h (i r) : ∃ y : Point (A (i,r)), i ∈ E →
      (D i).Eventually fun x => piece r x < s i r y x := by
    by_cases hi : i ∈ E
    · obtain ⟨y,hy⟩ := (hs i r hi).cofinal (piece r)
      exact ⟨y,fun _ => hy⟩
    exact ⟨Classical.choice (point_nonempty (ha _)),fun he => (hi he).elim⟩
  choose y hy using h
  have ht := w.width_test hle hwidth
    (P := fun i r x => piece r x < s i r (y i r) x) (fun i hi r => hy i r hi)
  refine ⟨fun p => y p.1 p.2,U.eventually_mono ht ?_⟩
  intro x hx
  simpa only [piece,dif_pos rfl,widthImage] using hx

end InfinitaryCombinatorics.PCF

/-!
# Variable finite selectors over arbitrary proper extensions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {M : I → ℕ} {τ : Cardinal.{u}}
  {A : I × ℕ → Cardinal.{u}} {B : ℕ → X → Cardinal.{u}}
  {s : ∀ i r, Point (A (i,r)) → Section (B r)}

/-- The extension itself need not be a Fubini law. The comparison
uses the exact pushforward of U on pairs, not a second choice of U. -/
theorem SplitLaw.width_tcf (w : SplitLaw J D E π)
    (hu : U.IsProper) (hle : (J.fubini D).Le U)
    (hwidth : U.Eventually fun x => g x ≤ M (π x))
    (ha : ∀ p, (A p).IsRegular) (hb : ∀ r x, (B r x).IsRegular)
    (ht : ∀ i ∈ E, ∀ r, HasTrueCofinality (frame (B r) (D i)) (length (A (i,r)))) :
    HasTrueCofinality (frame A (U.pushforward fun x => (π x,g x))) (length τ) ↔
      HasTrueCofinality (frame (fun x => B (g x) x) U) (length τ) := by
  classical
  have h (i r) : ∃ s : Point (A (i,r)) → Section (B r), i ∈ E → RowScale (D i) s := by
    by_cases hi : i ∈ E
    · obtain ⟨s,hs⟩ := row_scale_exists (hb r) (w.inner i hi) (ht _ hi r)
      exact ⟨s,fun _ => hs⟩
    exact ⟨fun _ x => Classical.choice (point_nonempty (hb r x)),fun he => (hi he).elim⟩
  choose s hs using h
  have hx : SplitOrder (U.pushforward fun x => (π x,g x)) U A
      (fun x => B (g x) x) (widthImage π g s) :=
    ⟨w.width_strict hle hwidth hs,w.width_cofinal hle hwidth ha hb hs⟩
  exact hx.tcf (hu.pushforward _) hu ha (fun x => hb (g x) x)

end InfinitaryCombinatorics.PCF

/-!
# Projection over extensions that need not split
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {M : I → ℕ} {τ : Cardinal.{u}}
  {A : I × ℕ → Cardinal.{u}} {B : ℕ → X → Cardinal.{u}}
  {s : ∀ i r, Point (A (i,r)) → Section (B r)}

/-- Discard the auxiliary zero coordinate using an explicit
cofinal map of products. No progressivity assumption is needed. -/
theorem SplitLaw.extension_iff (w : SplitLaw J D E π)
    {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    (hu : U.IsProper) (hle : (J.fubini D).Le U)
    (ha : ∀ i, (a i).IsRegular) (hb : ∀ x, (b x).IsRegular)
    (ht : ∀ i ∈ E, HasTrueCofinality (frame b (D i)) (length (a i))) :
    HasTrueCofinality (frame a (U.pushforward π)) (length τ) ↔
    HasTrueCofinality (frame b U) (length τ) := by
  let a' (p : I × ℕ) := a p.1
  let Y := U.pushforward fun x => (π x,(0 : ℕ))
  let Φ (s : Section a) : Section a' := fun p => s p.1
  have hm : SplitOrder (U.pushforward π) Y a a' Φ := by
    refine ⟨fun _ _ => Iff.rfl,fun z => ?_⟩
    have hz (i : I) : ∃ y : Point (a i), z (i,0) < y := by
      letI := Cardinal.noMaxOrder (ha i).aleph0_le
      exact exists_gt (α := Point (a i)) _
    choose y hy using hz
    exact ⟨y,U.eventually_of_forall fun x => hy (π x)⟩
  exact (hm.tcf (hu.pushforward _) (hu.pushforward _) ha (fun p => ha p.1)).trans
    (w.width_tcf (A := a') (B := fun _ => b) (g := fun _ => 0) (M := fun _ => 0)
      hu hle (U.eventually_of_forall fun _ => le_rfl) (fun p => ha p.1)
      (fun _ => hb) (fun i hi _ => ht i hi))

end InfinitaryCombinatorics.PCF

/-!
# The original two-axis assignment and the low selector on the same domain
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

noncomputable section

/-- The entire graph still uses the given original station and
height. Nothing here selects a fixed representative per station. -/
def widthAssigned (k : Point δ → Cardinal.{u}) (R : ℕ) (p : Point δ × ℕ) : Cardinal.{u} :=
  horizontalRow k (aboveSlot R p.2 p.1) p.1

def widthProfile (v : Point δ → ℕ → Point δ → Cardinal.{u})
    (H : Point δ → Point δ → ℕ) (q : Point δ → Point δ) (h : Point δ → ℕ)
    (l : Point δ) : Cardinal.{u} :=
  cutProfile (v (q l)) (H (q l)) (h l) l

end

theorem LowCutAssembly.pair_iff (z : LowCutAssembly k S i R e x v H q)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hm : U.Eventually fun l => h l ≤ M (q l)) :
    HasTrueCofinality (frame (widthAssigned k R) (U.pushforward fun l => (q l,h l))) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) := by
  have ha (p : Point δ × ℕ) : (widthAssigned k R p).IsRegular :=
    rowArray_regular hk (p.1,aboveSlot R p.2 p.1)
  exact (z.split hj he).width_tcf
    (B := fun r => cutSubstitute v H q (fun _ => r)) hu hle hm ha
    (fun r l => (z.bound (fun _ => r) l).1)
    (fun j hj r => z.inner (fun _ => r) j hj)

theorem LowCutAssembly.extension_iff (z : LowCutAssembly k S i R e x v H q)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (h : Point δ → ℕ) :
    HasTrueCofinality
      (frame (fun j => horizontalRow k (aboveSlot R (h j) j) j) (U.pushforward q)) (length τ) ↔
      HasTrueCofinality (frame (cutSubstitute v H q h) U) (length τ) :=
  (z.split hj he).extension_iff hu hle
    (fun j => rowArray_regular hk (j,aboveSlot R (h j) j)) (fun l => (z.bound h l).1) (z.inner h)

end InfinitaryCombinatorics.PCF

/-!
# Same-law equivalence before and after finite-width lowering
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

/-- The two products have unequal coordinates on the relevant
support. They nonetheless have the same true cofinalities on U,
not just on some auxiliary ultrafilter. -/
theorem LowCutAssembly.same_law_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hm : U.Eventually fun l => h l ≤ M (q l)) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) := by
  let p (l) := (q l,h l)
  let r (a : Point δ × ℕ) := (a.1,aboveSlot R a.2 a.1)
  have ha := rowArray_regular hr.aleph
  have hp := rowArray_progressive hr.aleph hr.size
  have hi (x : Point δ × ℕ) : #(Point δ) < rowArray k x :=
    (hr.size x.1).trans (base_lt_horizontalRow k _ _)
  have h₁ := hr.system.readout_iff (τ := τ) ha hp hi hu (r ∘ p)
  have h₂ := hr.system.readout_iff (τ := τ) ha hp hp (hu.pushforward p) r
  exact h₁.trans (h₂.symm.trans (z.pair_iff hr.aleph hj he hu hle hm))

theorem LowCutAssembly.separated (z : LowCutAssembly k S i R e x v H q)
    (hg : StrictMono k) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hle : (K.fubini (innerCutLaw x)).Le U) (h : Point δ → ℕ) :
    U.Eventually fun l => widthProfile v H q h l < k l ∧ k l < k (q l) ∧
      k (q l) < widthAssigned k R (q l,h l) := by
  have hm : K.Eventually (· ∈ (range e)) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  apply hle
  apply K.eventually_mono hm
  intro j hj
  have ha : (innerCutLaw x j).Eventually fun l => l < j :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun m => ((z.layers j hj).sites m).2
  apply (innerCutLaw x j).eventually_mono ((innerCutLaw x j).eventually_and ha (z.cells _ hj))
  intro l hl
  exact ⟨((z.layers (q l) (z.addr l)).bound (h l) l).2,
    hg (hl.1.trans_eq hl.2.1.symm),base_lt_horizontalRow k _ _⟩

end InfinitaryCombinatorics.PCF
