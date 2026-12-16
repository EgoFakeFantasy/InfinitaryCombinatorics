import InfinitaryCombinatorics.PCF.Sh805.WidthReadout

/-!
# Ownerwise tail gates on inner laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {Z : Set X}

/-- On each fibre intersect the available tests with the height cap
and the filter of height tails. Improper fibres are allowed here. -/
def escapeGate (L : Ideal X) (g : X → ℕ) (Z : Set X) : Ideal X where
  Small A := ∃ m, L.Eventually fun x => m < g x → x ∈ Z → ¬ A x
  empty_small := ⟨0,L.eventually_of_forall fun _ _ _ h => h⟩
  subset_small := by
    intro A B h h'
    obtain ⟨m,hm⟩ := h
    exact ⟨m,L.eventually_mono hm fun x hx ha hb hc => hx ha hb (h' x hc)⟩
  union_small := by
    intro A B ha hb
    obtain ⟨m,hm⟩ := ha
    obtain ⟨n,hn⟩ := hb
    exact ⟨max m n,L.eventually_mono (L.eventually_and hm hn) fun _ h hx hz h' =>
      h'.elim (h.1 ((le_max_left _ _).trans_lt hx) hz)
        (h.2 ((le_max_right _ _).trans_lt hx) hz)⟩

theorem escapeGate_le (L : Ideal X) (g : X → ℕ) (Z : Set X) :
    L.Le (escapeGate L g Z) := by
  intro A ha
  exact ⟨0,L.subset_small ha fun _ h => not_not.mp fun hn => h fun _ _ => hn⟩

theorem escapeGate_in (L : Ideal X) (g : X → ℕ) (Z : Set X) :
    (escapeGate L g Z).Eventually (· ∈ Z) :=
  ⟨0,L.eventually_of_forall fun _ _ hz hn => hn hz⟩

theorem escapeGate_diverges (L : Ideal X) (g : X → ℕ) (Z : Set X) :
    HeightDiverges (escapeGate L g Z) g :=
  fun n => ⟨n,L.eventually_of_forall fun _ h _ hn => hn h⟩

end InfinitaryCombinatorics.PCF

/-!
# Compatibility of ownerwise divergence with arbitrary extensions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {Z : Set X}

theorem SplitLaw.project_le (w : SplitLaw J D E π)
    (hle : (J.fubini D).Le U) : J.Le (U.pushforward π) := by
  intro A hA
  have ha : ((J.fubini D).pushforward π).Small A := by rw [w.project]; exact hA
  exact hle _ ha

/-- A bound chosen separately inside each fibre can be lifted to U
when the height beats every owner-dependent threshold. Only inclusion
of the gated product in U is asserted. -/
theorem SplitLaw.escape_le (w : SplitLaw J D E π)
    (hle : (J.fubini D).Le U) (hz : U.Eventually (· ∈ Z))
    (hg : ∀ M : I → ℕ, U.Eventually fun x => M (π x) < g x) :
    ((U.pushforward π).fubini (fun j => escapeGate (D j) g Z)).Le U := by
  classical
  intro A hA
  let P (j) := (escapeGate (D j) g Z).Small A
  have hP : U.Eventually fun x => P (π x) := hA
  have ht : ∀ j, P j → ∃ m, (D j).Eventually fun x => m < g x → x ∈ Z → ¬ A x :=
    fun _ h => h
  choose! M hM using ht
  have hh : U.Eventually fun x => P (π x) → M (π x) < g x → x ∈ Z → ¬ A x := by
    apply hle
    apply J.eventually_mono w.large
    intro j hj
    by_cases hp : P j
    · apply (D j).eventually_mono ((D j).eventually_and (w.cells j hj) (hM j hp))
      intro x h
      rw [h.1]
      exact fun _ => h.2
    · apply (D j).eventually_mono (w.cells j hj)
      intro x h
      rw [h]
      exact fun h' => (hp h').elim
  exact U.subset_small (U.eventually_and hh
    (U.eventually_and hP (U.eventually_and (hg M) hz))) fun _ ha h =>
      h.1 h.2.1 h.2.2.1 h.2.2.2 ha

end InfinitaryCombinatorics.PCF

/-!
# Honest inner products at almost all owners
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {Z : Set X}

/-- Improper gated fibres disappear under the actual projected ideal;
no disintegration of the extension is needed. -/
theorem SplitLaw.escape_split (w : SplitLaw J D E π)
    (hu : U.IsProper) (hle : (J.fubini D).Le U) (hz : U.Eventually (· ∈ Z))
    (hg : ∀ M : I → ℕ, U.Eventually fun x => M (π x) < g x) :
    SplitLaw (U.pushforward π) (fun j => escapeGate (D j) g Z)
      {j | j ∈ E ∧ (escapeGate (D j) g Z).IsProper} π := by
  let F (j) := escapeGate (D j) g Z
  have hc (j) (hj : j ∈ E) : (F j).Eventually fun x => π x = j :=
    escapeGate_le _ _ _ _ (w.cells j hj)
  have he : (U.pushforward π).Eventually (· ∈ E) := w.project_le hle _ w.large
  refine ⟨hu.pushforward π, (U.pushforward π).eventually_and he ?_,
    fun _ h => h.2, fun j h => hc j h.1⟩
  change U.Small fun x => ¬(F (π x)).IsProper
  apply w.escape_le hle hz hg
  change (U.pushforward π).Eventually fun j => (F j).Small fun x => ¬(F (π x)).IsProper
  apply (U.pushforward π).eventually_mono he
  intro j hj
  by_cases hp : (F j).IsProper
  · apply (F j).subset_small (hc j hj)
    intro x hx h
    rw [h] at hx
    exact hx hp
  · have hall : (F j).Small (fun _ => True) := not_not.mp hp
    exact (F j).subset_small hall fun _ _ => trivial

end InfinitaryCombinatorics.PCF

/-!
# The low diagonal on genuine owner-escaping extensions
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

theorem LowCutAssembly.escape_low (z : LowCutAssembly k S i R e x v H q)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => g l ≤ H (q l) l)
    (hg : ∀ M : Point δ → ℕ, U.Eventually fun l => M (q l) < g l) :
    HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward q)) (length τ) ↔
      HasTrueCofinality (frame (fun l => v (q l) (g l) l) U) (length τ) := by
  let Z := {l | g l ≤ H (q l) l}
  let D (j) := escapeGate (innerCutLaw x j) g Z
  have w := z.split hj he
  have w' := w.escape_split (Z := Z) hu hle hz hg
  have hl := w.escape_le (Z := Z) hle hz hg
  have ha (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hb (l) := (z.layers (q l) (z.addr l)).rows.regular (g l) l
  apply w'.extension_iff hu hl ha hb
  intro j hj'
  have y := z.layers j hj'.1
  have hc : (D j).Eventually fun l => q l = j := w'.cells j hj'
  have hh : (D j).Eventually fun l => g l ≤ H j l := by
    apply (D j).eventually_mono ((D j).eventually_and hc (escapeGate_in _ _ _))
    intro l h'
    rw [← h'.1]
    exact h'.2
  have ht := (y.sweep.2 _ hj'.2 (escapeGate_le _ _ _)
    g (escapeGate_diverges _ _ _) hh).2
  exact tcf_of_eventual_eq (fun l => y.rows.regular (g l) l) hb hj'.2 (ha j)
    ((D j).eventually_mono hc fun l h' => congrArg (fun p => v p (g l) l) h'.symm) ht

end InfinitaryCombinatorics.PCF

/-!
# Ownerwise divergence recovers the genuine high terminal reading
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

/-- No formal low product is used here: the original pp at each
owner's omega block fixes every signed generator test on the high side. -/
theorem CutRowData.escape_rows (hr : CutRowData k μ G C)
    (hu : U.IsProper)
    (hg : ∀ M : Point δ → ℕ, U.Eventually fun l => M (q l) < g l) :
    HasTrueCofinality (frame (fun l => horizontalRow k (R + g l + 1) (q l)) U)
      (length τ) ↔
    HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward q)) (length τ) := by
  let p (l) := (q l,R + g l + 1)
  let t (j : Point δ) := (j,(0 : ℕ))
  have ha := rowArray_regular hr.aleph
  have hp := rowArray_progressive hr.aleph hr.size
  have hi (y : Point δ × ℕ) : #(Point δ) < rowArray k y :=
    (hr.size y.1).trans (base_lt_horizontalRow k _ _)
  have h' (ξ) : U.Eventually fun l => (p l ∈ G ξ ↔ t (q l) ∈ G ξ) := by
    choose M hM using hr.system.block_agreement hr.aleph hr.size hr.vertical ξ
    exact U.eventually_mono (hg M) fun l hl =>
      hM (q l) (q l) rfl _ (hl.le.trans (Nat.le_add_left _ _))
  refine (hr.system.readout_iff ha hp hi hu p).trans (Iff.trans ?_
    (hr.system.readout_iff ha hp hi (hu.pushforward q) t).symm)
  constructor
  · intro hh
    exact ⟨U.eventually_mono (U.eventually_and (h' τ) hh.1) fun _ hh' => hh'.1.mp hh'.2,
      fun ξ hξ => U.eventually_mono (U.eventually_and (h' ξ) (hh.2 ξ hξ))
        fun _ h ht => h.2 (h.1.mpr ht)⟩
  intro hh
  exact ⟨U.eventually_mono (U.eventually_and (h' τ) hh.1) fun _ h => h.1.mpr h.2,
    fun ξ hξ => U.eventually_mono (U.eventually_and (h' ξ) (hh.2 ξ hξ))
      fun _ h ht => h.2 (h.1.mp ht)⟩

end InfinitaryCombinatorics.PCF

/-!
# Exact recovery at the height of the terminal on every escaping extension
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

/-- Positive slots above all owner bounds have the actual terminal
value, on both sides of the strict descent. -/
theorem LowCutAssembly.escape_value {T : Set (Point δ)}
    (z : LowCutAssembly k S i R e x v H q) (p : FirstGapLadder k μ T i t a e c)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => g l ≤ H (q l) l)
    (hg : ∀ M : Point δ → ℕ, U.Eventually fun l => M (q l) < g l) :
    HasTrueCofinality (frame (fun l => horizontalRow k (R + g l + 1) (q l)) U)
      (length (c 0)) ∧
    HasTrueCofinality (frame (fun l => v (q l) (g l) l) U) (length (c 0)) := by
  have ht : HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward q))
      (length (c 0)) :=
    p.toStationRowLadder.slot_extension hr.aleph (hu.pushforward q)
      (fun A hA => (z.split hj he).project_le hle A (he A hA)) 0
  exact ⟨(hr.escape_rows hu hg).mpr ht, (z.escape_low hr.aleph hj he hu hle hz hg).mp ht⟩

end InfinitaryCombinatorics.PCF

/-!
# All height selections under the calibrated cap on one ultrafilter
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

theorem LowCutAssembly.positive_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsUltrafilterDual) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => g l ≤ H (q l) l) :
    HasTrueCofinality (frame (fun l => horizontalRow k (R + g l + 1) (q l)) U)
      (length τ) ↔
    HasTrueCofinality (frame (fun l => v (q l) (g l) l) U) (length τ) := by
  classical
  by_cases hM : ∃ M : Point δ → ℕ, U.Eventually fun l => g l ≤ M (q l)
  · obtain ⟨M,hm⟩ := hM
    exact z.same_law_iff (h := fun l => g l + 1) (M := fun j => M j + 1)
      hr hj he hu.1 hle (U.eventually_mono hm fun _ h' => Nat.succ_le_succ h')
  have hg (M : Point δ → ℕ) : U.Eventually fun l => M (q l) < g l :=
    U.eventually_mono ((hu.eventually_or_eventually_not
      (fun l => g l ≤ M (q l))).resolve_left fun h' => hM ⟨M,h'⟩) fun _ h' => not_le.mp h'
  exact (hr.escape_rows hu.1 hg).trans (z.escape_low hr.aleph hj he hu.1 hle hz hg)

/-- Terminal and all late positive slots may be mixed on exactly U.
The only surviving guard is the cap from the true low EUB profiles. -/
theorem LowCutAssembly.capped_iff (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsUltrafilterDual) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => h l ≤ H (q l) l + 1) :
    HasTrueCofinality (frame (fun l => widthAssigned k R (q l,h l)) U) (length τ) ↔
      HasTrueCofinality (frame (widthProfile v H q h) U) (length τ) := by
  rcases hu.eventually_or_eventually_not (fun l => h l = 0) with heq|hne
  · exact z.same_law_iff (M := fun _ => 0) hr hj he hu.1 hle
      (U.eventually_mono heq fun _ h' => h'.le)
  let y (l) := h l - 1
  have hy : U.Eventually fun l => y l ≤ H (q l) l :=
    U.eventually_mono hz fun l hl => by dsimp [y]; omega
  have co (P : Point δ → ℕ → Cardinal.{u}) (hP : ∀ l m, (P l m).IsRegular) :
      HasTrueCofinality (frame (fun l => P l (h l)) U) (length τ) ↔
      HasTrueCofinality (frame (fun l => P l (y l + 1)) U) (length τ) := by
    have eq : U.Eventually fun l => P l (h l) = P l (y l + 1) :=
      U.eventually_mono hne fun l hl => congrArg (P l) (by dsimp [y]; omega)
    have ha l := hP l (h l)
    have hb l := hP l (y l + 1)
    exact ⟨fun t => tcf_of_eventual_eq ha hb hu.1 (true_length_regular ha hu.1 t) eq t,
      fun t => tcf_of_eventual_eq hb ha hu.1 (true_length_regular hb hu.1 t)
        (U.eventually_mono eq fun _ h' => h'.symm) t⟩
  have ha := co (fun l m => widthAssigned k R (q l,m))
    (fun l m => rowArray_regular hr.aleph (q l,aboveSlot R m (q l)))
  have hb := co (fun l m => cutProfile (v (q l)) (H (q l)) m l)
    (fun l m => ((z.layers (q l) (z.addr l)).bound m l).1)
  exact ha.trans ((z.positive_iff hr hj he hu hle hy).trans hb.symm)

end InfinitaryCombinatorics.PCF
