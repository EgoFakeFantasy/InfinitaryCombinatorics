import Formalizations.UniversalNull.RandomUniformCells

/-! Remove the open error from each word cylinder. Keep only positive
remainders. Their union covers the complement of the error modulo null. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
variable {Q M' E' I' J' L' U' V' W' Y' : M.Domain}

section
variable (M : Structure.{u})
set_predicate Residue_d / residue_m (P U n x Y) in M :=
  ⟪∀ y, y ∈ Y ↔ y ∈ P ∧ y ∉ U ∧ CantorMass.agree_sat_l(n,x,y)⟫
end

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate ResidualCells_d / residualCells_m (w P D U n Q) in M using K₀ :=
  ⟪Q ⊆ D ∧ (∀ W, Formula.satisfies_isPowerSet_iff(W,n) →
    Formula.satisfies_cardinalLessOrEqual_iff(Q,W)) ∧
    ∃ N, CantorMass.null_sat_l(w,P,N) ∧ ∀ x ∈ P, x ∉ U → x ∉ N →
      ∃ Y ∈ Q, residue_sat_l(P,U,n,x,Y)⟫

theoremₛ residual_cells (hw : M.IsOmega w) (random : Full_d pairs w P D V)
    (hn : M.mem n w) (op : Open_d M w P U) :
    ∃ Q, ResidualCells_d pairs w P D U n Q := by
  have py := random.2.1.1
  obtainₛ W,pw := ⟪𝒫(n)⟫
  obtainₛ B,pb := ⟪𝒫(P)⟫
  obtainₛ f,fn,law := ⟪x ∈ W ↦ Y ∈ B | residue_sat_l(P,U,n,x,Y)⟫ using pairs
  case total =>
    intro x _
    obtainₛ Y,cut := ⟪y ∈ P | y ∉ U ∧ CantorMass.agree_sat_l(n,x,y)⟫
    exact ⟨Y,cut⟩
  case unique => exact fun _ _ Y T a b => Z.1.eq_of_same_members Y T fun y => (a y).trans (b y).symm
  case bound => exact fun _ Y _ a => (pb Y).mpr (fun y h => ((a y).mp h).1)
  obtainₛ R,ran := ⟪ranₛ(f)⟫
  obtainₛ Q,cut := ⟪Y ∈ R | Y ∈ D⟫
  obtainₛ E,bad := ⟪Y ∈ R | Y ∉ D⟫
  obtainₛ N,un := ⟪⋃E⟫
  have rw' := family_size Z fn ran
  have count : card E w := by
    obtain_dep ⟨m,hm,wm⟩ := small_words Z hw hn pw
    exact trans Z (inc Z fun Y h => ((bad Y).mp h).1) (trans Z rw'
      (trans Z wm (inc Z ((hw.isOrdinal kp).transitive.memberSubset hm))))
  have nu : Null_d pairs w P N := by
    apply countable_union Z hw py count _ (fun x h => (un x).mp h)
    intro Y h
    obtain ⟨yr,yd⟩ := (bad Y).mp h
    obtain_dep ⟨x,xy⟩ := (ran Y).mp yr
    have res := ((law x Y).mp xy).2
    obtain_dep ⟨C,cyl⟩ := tube Z P n x
    have my : Meas_d pairs w P Y := by
      apply meas_diff Z hw py (meas_open Z hw py (open_of_clopen (clopen_tube hn cyl)))
        (meas_open Z hw py op)
      intro y
      rw [cyl y,res y]
      exact ⟨fun a => ⟨⟨a.1,a.2.2⟩,a.2.1⟩,fun a => ⟨a.1.1,a.2,a.1.2⟩⟩
    exact Classical.byContradiction (fun ne => yd ((random.1 Y).mpr ⟨my,ne⟩))
  refine ⟨Q,fun Y h => ((cut Y).mp h).2,?_,N,nu,?_⟩
  · intro A pa
    exact trans Z (inc Z fun Y h => ((cut Y).mp h).1)
      (trans Z rw' (inc Z fun x h => (pa x).mpr ((pw x).mp h)))
  intro x hx xu xn
  obtainₛ c,part := ⟪j ∈ n | j ∈ x⟫
  have cx : CantorMass.Agree_d M n c x := fun j hj =>
    (part j).trans ⟨And.right,fun h => ⟨hj,h⟩⟩
  obtain_dep ⟨Y,_,cy⟩ := fn.2.2 c ((pw c).mpr (fun j h => ((part j).mp h).1))
  have yr := (ran Y).mpr ⟨c,cy⟩
  have res := ((law c Y).mp cy).2
  have yd : M.mem Y D := Classical.byContradiction (fun h =>
    xn ((un x).mpr ⟨Y,(bad Y).mpr ⟨yr,h⟩,(res x).mpr ⟨hx,xu,cx⟩⟩))
  exact ⟨Y,(cut Y).mpr ⟨yr,yd⟩,fun y => (res y).trans (and_congr_right fun _ =>
    and_congr_right fun _ => ⟨link (CantorMass.flip cx),link cx⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
