import InfinitaryCombinatorics.PCF.TerminalStairClub
import InfinitaryCombinatorics.PCF.GeneratorCompression

/-!
# Labels obtained by genuine cut laws

A label in this image need not have its named site in the source
club. It has to be read on that same club by an actual tail law.
Composing such laws does not change the original cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

/-- The source law contains each strict tail below i. -/
def AtTail (a : Point δ → Cardinal.{u}) (C : Set (Point δ)) (i : Point δ)
    (ν : Cardinal.{u}) : Prop :=
  ∃ V, CutLaw C i V ∧ HasTrueCofinality (frame a V) (length ν)

theorem AtTail.onSupport (h : AtTail a C i ν) : OnSupport a C ν := by
  obtain ⟨V,hv,ht⟩ := h
  exact ⟨V,hv.ultra,fun hh => (hv.ultra.small_iff_not_eventually _).mp hh
    (V.eventually_mono hv.sites fun _ hi => hi.1),ht⟩

theorem AtTail.mono (h : AtTail a C i ν) (hs : C ⊆ X) : AtTail a X i ν := by
  obtain ⟨V,hv,ht⟩ := h
  exact ⟨V,⟨hv.ultra,V.eventually_mono hv.sites fun _ hi =>
    ⟨hs hi.1,hi.2⟩,hv.finalSeg⟩,ht⟩

/-- Keep the original coordinates, including repetitions of labels. -/
def tailImage (a : Point δ → Cardinal.{u}) (C : Set (Point δ)) (i : Point δ) :
    Set (Point δ) := {t | AtTail a C i (a t)}

/-- PCF on the named image lifts back to a genuine tail law.
Only the original progressivity hypothesis is used. -/
theorem OnSupport.tailImage_lift (h : OnSupport a (tailImage a C i) ν)
    (hr : ∀ j, (a j).IsRegular) (hp : ∀ j, #(Point δ) < a j) :
    AtTail a C i ν := by
  classical
  let T := tailImage a C i
  obtain ⟨V,hv,hn,ht⟩ := h
  have he : V.Eventually T := (hv.small_or_compl_small _).resolve_left hn
  obtain ⟨z,hz,_⟩ := OnSupport.lower (S := T) ⟨V,hv,hn,ht⟩ hr
  let r (t : Point δ) := if t ∈ T then t else z
  have hb (t) : AtTail a C i (a (r t)) := by
    change r t ∈ T
    unfold r
    split <;> assumption
  choose W hw hW using hb
  obtain ⟨ρ,hρ,hρ'⟩ := ultra_tcf_indexed hr hv
  have hν : ν.IsRegular := unique_tcf _ hρ' ht ▸ hρ
  have h' := tcf_of_eventual_eq hr (fun j => hr (r j)) hv.1 hν
    (V.eventually_mono he fun j hj => by
      change j ∈ T at hj
      simp only [r,if_pos hj]) ht
  refine ⟨V.fubini W,⟨hv.fubini W (fun j => (hw j).ultra),?_,?_⟩,
    fubini_tcf hr hp W (fun j => (hw j).ultra) hW hv h'⟩
  · exact (Ideal.fubini_eventually_iff V W _).mpr
      (V.eventually_of_forall fun j => (hw j).sites)
  · intro j hj
    exact (Ideal.fubini_eventually_iff V W _).mpr
      (V.eventually_of_forall fun l => (hw l).finalSeg j hj)


end InfinitaryCombinatorics.PCF
