import Formalizations.UniversalNull.BoundCoding
import InfinitaryCombinatorics.Forcing.Boolean.BaireValues

/-! Mix a single escaping partition name and use the library Boolean
value of eventual domination. This step needs no chain condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

open InfinitaryCombinatorics.Forcing.Boolean
variable {B : Type} [CompleteBooleanAlgebra B] {K : Type}

theorem Digits.leStar_major (d t : Digits B) :
    leStar d.val t.val ≤ d.major.val t.bin := by
  apply (d.major_iff _).mpr
  refine ⟨fun j => by simp only [Digits.bin_pair,t.total,le_top],?_⟩
  apply bot_unique
  rw [leStar,iSup_inf_eq]
  refine iSup_le fun l => ?_
  apply (inf_le_inf_left _ (iInf_le _ l)).trans
  rw [inf_iSup_eq]
  refine iSup_le fun j => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun b => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun n => ?_
  rw [Digits.bin_pair,Digits.above,inf_iSup_eq,inf_iSup_eq]
  refine iSup_le fun m => ?_
  rw [inf_iSup_eq,inf_iSup_eq]
  refine iSup_le fun r => ?_
  have h : (⨅ i ≥ l, relationValue (· ≤ ·) (d.val i) (t.val i)) ≤
      (d.val j m ⊓ t.val j n)ᶜ :=
    (iInf_le_of_le j (iInf_le_of_le b
      (iInf_le_of_le m (iInf_le_of_le n (iInf_le _ (not_le_of_gt r))))))
  rw [inf_comm (t.val j n)]
  exact (inf_le_inf_right _ h).trans compl_inf_eq_bot.le

theorem Digits.major_local {a : B} {d g : Digits B}
    (h : ∀ j n, a ⊓ g.val j n = a ⊓ d.val j n) (t : Digits B) :
    a ⊓ g.major.val t.bin = a ⊓ d.major.val t.bin := by
  have e : a ⊓ g.jump t.bin = a ⊓ d.jump t.bin := by
    simp only [jump,above,inf_iInf,inf_iSup_eq]
    refine iInf_congr fun l => iSup_congr fun j => iSup_congr fun b =>
      iSup_congr fun n => iSup_congr fun m => iSup_congr fun r => ?_
    rw [inf_left_comm a,h,inf_left_comm]
  change a ⊓ (_ ⊓ (g.jump t.bin)ᶜ) = a ⊓ (_ ⊓ (d.jump t.bin)ᶜ)
  rw [inf_left_comm a,agree_compl e,inf_left_comm]

theorem NoDom.escape (h : NoDom B K) (F : K → Digits B) :
    ∃ g : Digits B, ∀ i, leStar g.val (F i).val = ⊥ := by
  let a (d : Digits B) := (⨆ i, d.major.val (F i).bin)ᶜ
  have full : (⨆ d, a d) = ⊤ := by
    have e := h (fun i => (F i).bin) (⨅ d : Digits B, ⨆ i, d.major.val (F i).bin)
      (fun d => iInf_le _ d)
    unfold a
    rw [← compl_iInf,e,compl_bot]
  obtain ⟨w,m,y,r⟩ := refine_cover a full
  obtain ⟨g,s⟩ := Digits.mix w y r id
  refine ⟨g,fun i => ?_⟩
  apply bot_unique
  rw [← top_inf_eq (leStar _ _),← y,iSup_inf_eq]
  refine iSup_le fun d => ?_
  apply (inf_le_inf_left _ (g.leStar_major (F i))).trans
  rw [Digits.major_local (d := d) (s d)]
  exact (inf_le_inf (m d) (le_iSup (fun j => d.major.val (F j).bin) i)).trans
    compl_inf_eq_bot.le

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
