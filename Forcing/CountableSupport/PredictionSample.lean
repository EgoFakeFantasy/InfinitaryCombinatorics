import PredictionMass
import PredictionCount
import PredictionPartition

/-! The multiplicity estimate for finite families of measurable conditions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Prediction
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
open Escape
local_alias "says" => Escape.Says_d M
open DiagramCodes InternalRelation
open CantorMass
/-- Every internally finite list of events of mass greater than 2⁻ᵏ
has a sublist of positive intersection with relative size at least
2⁻ˡ for any l larger than k. Repetitions count with multiplicity.
The contrapositive form uses an arbitrary set W as the size bound. -/
theoremₛ positive_count (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (hl : M.mem l w) (kl : M.mem k l) (pd : M.IsPowerSetOf D l)
    (ff : fin w F) (fn : func f F I)
    (meas : ∀ X, M.mem X I → Meas_d pairs w P X ∧ ¬ CantorMass.Bound_d pairs w P k X)
    (dw : prod L D W)
    (cap : ∀ J, M.MemberSubset J I → fin w J →
      ∀ X, Intersection_d M P J X → ¬ Null_d pairs w P X →
      ∀ B, M.MemberSubset B F → (∀ i, M.mem i B → ∀ Y, ent i Y f → M.mem Y J) →
        card B W) : card F L := by
  obtain_dep ⟨R,ri,fr,ran⟩ := finite_range Z hw ff fn
  obtain_dep ⟨U,n,eu,hn,flat,good⟩ := partition Z hw py fr hl
    (fun X hx => (meas X (ri X hx)).1)
  obtainₛ V,pv := ⟪𝒫(n)⟫
  obtainₛ S,un := ⟪F ∪ V⟫
  obtainₛ H,_r,edge := ⟪i, t ∈ S | ∃ X, entry_sat_l(i,X,f) ∧ Trace_d(U,n,X,t)⟫ using pairs
  apply multiplicity Z hw ff (small_words Z hw hn pv) ((pv n).mpr (fun _ p => p)) dw (H := H)
  · intro i hi A part
    obtain_dep ⟨X,hx,ix⟩ := fn.2.2 i hi
    obtain ⟨mx,big⟩ := meas X hx
    apply trace_mass Z hw py hl kl pd eu hn pv mx.1 big
    intro t
    refine (part t).trans ⟨?_,?_⟩
    · rintro ⟨ht,it⟩
      obtain_dep ⟨Y,iy,seen⟩ := ((edge i t).mp it).2.2
      exact ⟨ht,fn.1.2 i Y X iy ix ▸ seen⟩
    rintro ⟨ht,tr⟩
    exact ⟨ht,(edge i t).mpr ⟨(un i).mpr (.inl hi),(un t).mpr (.inr ht),X,ix,tr⟩⟩
  intro t _ B cut
  by_cases ne : ∃ i, M.mem i B
  case neg => exact inc Z (fun i hi => (ne ⟨i,hi⟩).elim)
  obtain_dep ⟨i,hi⟩ := ne
  obtain_dep ⟨Y,iy,x,xy,ox,xt⟩ := ((edge i t).mp ((cut i).mp hi).2).2.2
  have xp := (meas Y (fn.output_mem_of_pairMember iy)).1.1 x xy
  obtainₛ J,hit := ⟪X ∈ R | x ∈ X⟫
  have jr : M.MemberSubset J R := fun X hx => ((hit X).mp hx).1
  obtain_dep ⟨C,meet⟩ := intersection Z P J
  refine cap J (fun X hx => ri X (jr X hx)) (ZF.finite_subset_l pairs zf fr jr) C meet
    (good x xp ox J jr (fun X hx => ((hit X).mp hx).2) C meet) B
    (fun j hj => ((cut j).mp hj).1) ?_
  intro j hj X jx
  obtain_dep ⟨Z',jz,y,yz,oy,yt⟩ := ((edge j t).mp ((cut j).mp hj).2).2.2
  have eq := fn.1.2 j Z' X jz jx
  subst Z'
  have xr := ran j X jx
  exact (hit X).mpr ⟨xr,flat X xr y yz oy x xp ox (CantorMass.link yt (flip xt))⟩

end Guardrail.Prediction
end InfinitaryCombinatorics.CountableSupport
