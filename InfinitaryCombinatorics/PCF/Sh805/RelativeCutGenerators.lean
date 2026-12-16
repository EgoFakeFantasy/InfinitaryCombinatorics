import InfinitaryCombinatorics.PCF.Sh805.JointCutReaders

/-!
# Adjoining exactly one common guard to a threshold ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {J L K U : Ideal X}
  {a b : X → Cardinal.{u}} {τ μ : Cardinal.{u}}

/-- The least ideal containing both J (the excluded observations) and L
(the intrinsic small sets). Explicit exceptional sets are retained. -/
def guardedIdeal (J L : Ideal X) : Ideal X where
  Small S := ∃ Z : X → Prop, J.Small Z ∧ L.Small fun x => S x ∧ ¬ Z x
  empty_small := ⟨_,J.empty_small,L.subset_small L.empty_small fun _ h => h.1⟩
  subset_small := by
    rintro S T ⟨Z,hZ,hS⟩ h
    exact ⟨Z,hZ,L.subset_small hS fun _ ht => ⟨h _ ht.1,ht.2⟩⟩
  union_small := by
    rintro S T ⟨Z,hZ,hS⟩ ⟨W,hW,hT⟩
    refine ⟨_,J.union_small hZ hW,L.subset_small (L.union_small hS hT) ?_⟩
    rintro x ⟨h|h,hn⟩
    · exact Or.inl ⟨h,fun hz => hn (Or.inl hz)⟩
    exact Or.inr ⟨h,fun hw => hn (Or.inr hw)⟩

theorem guardedIdeal_le : (guardedIdeal J L).Le U ↔ J.Le U ∧ L.Le U := by
  constructor
  · intro h
    refine ⟨fun S hS => h S ⟨S,hS,?_⟩,fun S hS => h S ⟨_,J.empty_small,?_⟩⟩
    · exact L.subset_small L.empty_small fun _ hx => hx.2 hx.1
    exact L.subset_small hS fun _ hx => hx.1
  rintro ⟨hj,hl⟩ S ⟨Z,hZ,hS⟩
  apply U.subset_small (U.union_small (hj _ hZ) (hl _ hS))
  intro x hx
  exact or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩

end InfinitaryCombinatorics.PCF

/-!
# Testing a guarded ideal on all admissible ultrafilters
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {J L K U : Ideal X}
  {a b : X → Cardinal.{u}} {τ μ : Cardinal.{u}}

theorem guardedIdeal_small_iff {S : X → Prop} :
    (guardedIdeal J L).Small S ↔
    ∀ V : Ideal X, V.IsUltrafilterDual → J.Le V → L.Le V → V.Small S := by
  constructor
  · intro h V _ hj hl
    exact guardedIdeal_le.mpr ⟨hj,hl⟩ _ h
  intro h
  by_contra hn
  obtain ⟨V,hv,he,hS⟩ :=
    (SetIdeal.positive_iff_ultra (guardedIdeal J L) {x | S x}).mp hn
  obtain ⟨hj,hl⟩ := guardedIdeal_le.mp he
  exact (hv.small_iff_not_eventually S).mp (h V hv hj hl) hS

theorem guardedIdeal_eq_of_ultra
    (h : ∀ V : Ideal X, V.IsUltrafilterDual → J.Le V → (L.Le V ↔ K.Le V)) :
    guardedIdeal J L = guardedIdeal J K := by
  apply Ideal.ext
  intro S
  rw [guardedIdeal_small_iff,guardedIdeal_small_iff]
  constructor
  · intro hs V hv hj hk
    exact hs V hv hj ((h V hv hj).mpr hk)
  intro hs V hv hj hl
  exact hs V hv hj ((h V hv hj).mp hl)

end InfinitaryCombinatorics.PCF

/-!
# Reading an absolute PCF threshold with only local progressivity
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {J L K U : Ideal X}
  {a b : X → Cardinal.{u}} {τ μ : Cardinal.{u}}

/-- The forward implication uses a generator on a progressive copy;
its intersection with the agreement locus works for the actual table
against *all* ultrafilters, not just those extending the given guard. -/
theorem threshold_le_iff (ha : ∀ x, (a x).IsRegular)
    (hu : U.IsUltrafilterDual) (hp : U.Eventually fun x => #X < a x)
    (ht : HasTrueCofinality (frame a U) (length μ)) :
    (belowIdeal a τ).Le U ↔ τ ≤ μ := by
  classical
  refine ⟨?_,positive_threshold a hu ht⟩
  intro hl
  by_contra! hμ
  obtain ⟨x,hx⟩ : ∃ x, #X < a x := by
    by_contra! hh
    exact hu.1.not_eventually_false (U.eventually_mono hp fun x hy => hy.not_ge (hh x))
  let b (z : X) := if #X < a z then a z else a x
  have hb (z) : (b z).IsRegular := by
    unfold b
    split
    · exact ha _
    exact ha _
  have hpb (z) : #X < b z := by
    unfold b
    split
    · assumption
    exact hx
  have he : U.Eventually fun z => a z = b z :=
    U.eventually_mono hp fun _ hz => (if_pos hz).symm
  have ht' := tcf_of_eventual_eq ha hb hu.1 (true_length_regular ha hu.1 ht) he ht
  obtain ⟨B,hB⟩ := jech_9_5 hb hpb
  have hB' : U.Eventually (· ∈ (B μ)) := ((hB.readout_iff hb hpb hpb hu.1 id).mp ht').1
  let S (z) := a z = b z ∧ z ∈ B μ
  have hs : (belowIdeal a τ).Small S := by
    intro V hv hv'
    have hS : V.Eventually S :=
      not_not.mp fun hn => hv' ((hv.small_iff_not_eventually S).mpr hn)
    obtain ⟨ν,hν,hval⟩ := ultra_tcf_indexed hb hv
    have hn : ¬ V.Small (· ∈ (B μ)) :=
      fun h => (hv.small_iff_not_eventually _).mp h (V.eventually_mono hS fun _ hz => hz.2)
    have hm := (cofBelow_iff b hval _).mp ((hB.generates μ).small V hv hn)
    have hval' := tcf_of_eventual_eq hb ha hv.1 hν
      (V.eventually_mono hS fun _ hz => hz.1.symm) hval
    exact (cofBelow_iff a hval' _).mpr (hm.trans_le (Order.succ_le_of_lt hμ))
  exact (hu.small_iff_not_eventually S).mp (hl S hs) (U.eventually_and he hB')

end InfinitaryCombinatorics.PCF

/-!
# All guarded thresholds are equivalent to same-law comparison
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {J L K U : Ideal X}
  {a b : X → Cardinal.{u}} {τ μ : Cardinal.{u}}

theorem guarded_threshold_eq_iff (ha : ∀ x, (a x).IsRegular)
    (hb : ∀ x, (b x).IsRegular)
    (hpa : J.Eventually fun x => #X < a x)
    (hpb : J.Eventually fun x => #X < b x) :
    (∀ ρ, guardedIdeal J (belowIdeal a ρ) = guardedIdeal J (belowIdeal b ρ)) ↔
    (∀ V : Ideal X, V.IsUltrafilterDual → J.Le V → ∀ ξ : Cardinal.{u},
      HasTrueCofinality (frame a V) (length ξ) ↔
        HasTrueCofinality (frame b V) (length ξ)) := by
  constructor
  · intro he V hv hj ξ
    obtain ⟨σ,_,hs⟩ := ultra_tcf_indexed ha hv
    obtain ⟨ν,_,hn⟩ := ultra_tcf_indexed hb hv
    have h (ρ) : ρ ≤ σ ↔ ρ ≤ ν := by
      rw [← threshold_le_iff ha hv (hj _ hpa) hs,← threshold_le_iff hb hv (hj _ hpb) hn]
      have ht := congrArg (fun C : Ideal X => C.Le V) (he ρ)
      simpa only [guardedIdeal_le,hj,true_and] using Iff.of_eq ht
    have hh := le_antisymm ((h σ).mp le_rfl) ((h ν).mpr le_rfl)
    subst ν
    exact ⟨fun t => unique_tcf _ hs t ▸ hn,fun t => unique_tcf _ hn t ▸ hs⟩
  intro h ρ
  apply guardedIdeal_eq_of_ultra
  intro V hv hj
  obtain ⟨σ,_,hs⟩ := ultra_tcf_indexed ha hv
  exact (threshold_le_iff ha hv (hj _ hpa) hs).trans
    (threshold_le_iff hb hv (hj _ hpb) ((h V hv hj σ).mp hs)).symm

end InfinitaryCombinatorics.PCF

/-!
# The complete hierarchy of thresholds on the two original joint tables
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
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}

theorem LowCutAssembly.joint_thresholds (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (τ : Cardinal.{u}) :
    guardedIdeal (stationCylinder (K.fubini (innerCutLaw x)))
        (belowIdeal (fun p => widthAssigned k R (pairOwner q p)) τ) =
    guardedIdeal (stationCylinder (K.fubini (innerCutLaw x)))
        (belowIdeal (jointLow v H q) τ) := by
  let J := stationCylinder (K.fubini (innerCutLaw x))
  have ha (p : Point δ × ℕ) : (widthAssigned k R (pairOwner q p)).IsRegular :=
    rowArray_regular hr.aleph (q p.1,aboveSlot R p.2 (q p.1))
  have hp : J.Eventually fun p => #(Point δ × ℕ) < widthAssigned k R (pairOwner q p) :=
    J.eventually_of_forall fun p =>
      rowArray_progressive hr.aleph hr.size (q p.1,aboveSlot R p.2 (q p.1))
  have hj : (K.fubini (innerCutLaw x)).Le (J.pushforward Prod.fst) :=
    stationCylinder_push (fun _ h' => h')
  exact (guarded_threshold_eq_iff ha (fun p => (z.joint_bounds p).1) hp
    (z.joint_progressive hr he hj)).mpr
      (fun _ hu hl _ => z.joint_ultra hr hk he hu (stationCylinder_le.mp hl)) τ

end InfinitaryCombinatorics.PCF

/-!
# The exceptional region can be discarded station by station, uniformly over slots
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X : Type u} {J L K U : Ideal X}
  {a b : X → Cardinal.{u}} {τ μ : Cardinal.{u}}

theorem cylinder_guard_small {Y : X × ℕ → Prop} {Q : Ideal (X × ℕ)} :
    (guardedIdeal (stationCylinder J) Q).Small Y ↔
      ∃ E : Set X, J.Small (· ∈ E) ∧ Q.Small fun p => Y p ∧ p.1 ∉ E := by
  constructor
  · rintro ⟨Z,hZ,hY⟩
    refine ⟨{l | ∃ r, Z (l,r)},hZ,Q.subset_small hY ?_⟩
    exact fun p hp => ⟨hp.1,fun hz => hp.2 ⟨p.2,hz⟩⟩
  rintro ⟨E,hE,hY⟩
  exact ⟨fun p => p.1 ∈ E,J.subset_small hE fun _ h => h.choose_spec,hY⟩

theorem Generates.guarded {S : Set X} (h : Generates a τ S) (J : Ideal X) (T : Set X) :
    (guardedIdeal J (belowIdeal a (Order.succ τ))).Small (· ∈ T) ↔
    (guardedIdeal J (belowIdeal a τ)).Small (· ∈ (T \ S : Set X)) := by
  constructor
  · rintro ⟨Z,hZ,hT⟩
    refine ⟨Z,hZ,(belowIdeal a τ).subset_small ((h {x | x ∈ T ∧ ¬ Z x}).mp hT) ?_⟩
    exact fun _ hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩
  rintro ⟨Z,hZ,hT⟩
  refine ⟨Z,hZ,(h {x | x ∈ T ∧ ¬ Z x}).mpr ?_⟩
  exact (belowIdeal a τ).subset_small hT fun _ hx => ⟨⟨hx.1.1,hx.2⟩,hx.1.2⟩

end InfinitaryCombinatorics.PCF

/-!
# High and low generators agree below the same threshold modulo one station exception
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
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}

/-- The generators may have been chosen independently on the two
tables. There is a single exceptional set of stations for their entire
symmetric difference, including all the height coordinates. -/
theorem LowCutAssembly.joint_generators {B F : Set (Point δ × ℕ)}
    (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hb : Generates (fun p => widthAssigned k R (pairOwner q p)) τ B)
    (hf : Generates (jointLow v H q) τ F) :
    ∃ E : Set (Point δ), (K.fubini (innerCutLaw x)).Small (· ∈ E) ∧
      (belowIdeal (fun p => widthAssigned k R (pairOwner q p)) τ).Small
        (fun p => (p ∈ B \ F ∨ p ∈ F \ B) ∧ p.1 ∉ E) ∧
      (belowIdeal (jointLow v H q) τ).Small
        (fun p => (p ∈ B \ F ∨ p ∈ F \ B) ∧ p.1 ∉ E) := by
  let J := stationCylinder (K.fubini (innerCutLaw x))
  let a (p) := widthAssigned k R (pairOwner q p)
  let b := jointLow v H q
  have eq (ρ) : guardedIdeal J (belowIdeal a ρ) = guardedIdeal J (belowIdeal b ρ) :=
    z.joint_thresholds hr hk he ρ
  have hB : (guardedIdeal J (belowIdeal a (Order.succ τ))).Small (· ∈ B) :=
    ⟨_,J.empty_small, (belowIdeal a _).subset_small hb.small fun _ h => h.1⟩
  have hF : (guardedIdeal J (belowIdeal b (Order.succ τ))).Small (· ∈ F) :=
    ⟨_,J.empty_small, (belowIdeal b _).subset_small hf.small fun _ h => h.1⟩
  rw [eq] at hB
  rw [← eq] at hF
  have h₁ := (hf.guarded J B).mp hB
  have h₂ := (hb.guarded J F).mp hF
  rw [← eq] at h₁
  have hs := (guardedIdeal J (belowIdeal a τ)).union_small h₁ h₂
  obtain ⟨E,hE,he'⟩ := cylinder_guard_small.mp hs
  rw [eq] at hs
  obtain ⟨W,hW,hw'⟩ := cylinder_guard_small.mp hs
  refine ⟨E ∪ W,(K.fubini (innerCutLaw x)).union_small hE hW,?_,?_⟩
  · exact (belowIdeal a τ).subset_small he' fun _ h => ⟨h.1,fun h' => h.2 (Or.inl h')⟩
  exact (belowIdeal b τ).subset_small hw' fun _ h => ⟨h.1,fun h' => h.2 (Or.inr h')⟩

/-- An actual system on the high table induces generators for the
entire guarded threshold hierarchy of the unmodified low table.
No existence of ordinary generators on the exceptional region is used. -/
theorem LowCutAssembly.joint_system (z : LowCutAssembly k S i R e x v H q)
    (hr : CutRowData k μ G C) (hk : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ B, JechSystem (fun p => widthAssigned k R (pairOwner q p)) B ∧
      ∀ τ (Y : Set (Point δ × ℕ)),
      (guardedIdeal (stationCylinder (K.fubini (innerCutLaw x)))
        (belowIdeal (jointLow v H q) (Order.succ τ))).Small (· ∈ Y) ↔
      (guardedIdeal (stationCylinder (K.fubini (innerCutLaw x)))
        (belowIdeal (jointLow v H q) τ)).Small (· ∈ (Y \ B τ : Set (Point δ × ℕ))) := by
  have ha (p : Point δ × ℕ) : (widthAssigned k R (pairOwner q p)).IsRegular :=
    rowArray_regular hr.aleph (q p.1,aboveSlot R p.2 (q p.1))
  have hp (p : Point δ × ℕ) : #(Point δ × ℕ) < widthAssigned k R (pairOwner q p) :=
    rowArray_progressive hr.aleph hr.size (q p.1,aboveSlot R p.2 (q p.1))
  obtain ⟨B,hB⟩ := jech_9_5 ha hp
  refine ⟨B,hB,?_⟩
  intro ξ Y
  rw [← z.joint_thresholds hr hk he,← z.joint_thresholds hr hk he]
  exact (hB.generates ξ).guarded _ _

end InfinitaryCombinatorics.PCF
