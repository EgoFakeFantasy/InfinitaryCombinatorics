import MassPieces

/-! Tags and product slices of an internal cover. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w

/-- Use the first component as a tag. Each slice is an actual copy
of the right factor. -/
theoremₛ tags (ix : prod W I X) :
    ∃ J, (∀ v i x, M.mem v W → KPair_d M v i x → Entry_d M i v J) ∧
      (∀ i j v, Entry_d M i v J → Entry_d M j v J → i = j) ∧
      ∀ i, M.mem i I → ∀ A, (∀ v, M.mem v A ↔ M.mem v W ∧ Entry_d M i v J) →
        card X A ∧ card A X := by
  obtainₛ D,un := ⟪I ∪ W⟫
  obtainₛ J,graph,read := ⟪i,v ∈ D | ∃ x, kpair_sat_l(v,i,x)⟫ using pairs
  have see v i x (hv : M.mem v W) (e : KPair_d M v i x) : Entry_d M i v J := by
    obtain_dep ⟨j,hj,y,_,d⟩ := (ix v).mp hv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M e d
    exact (read i v).mpr ⟨(un i).mpr (.inl hj),(un v).mpr (.inr hv),x,e⟩
  have same i j v (a : Entry_d M i v J) (b : Entry_d M j v J) : i = j := by
    obtain_dep ⟨x,hx⟩ := ((read i v).mp a).2.2
    obtain_dep ⟨y,hy⟩ := ((read j v).mp b).2.2
    exact (kpair_injective_l M hx hy).1
  refine ⟨J,see,same,?_⟩
  intro i hi A law
  obtainₛ f,fn,edge := ⟪x ∈ X ↦ v ∈ A | kpair_sat_l(v,i,x)⟫ using pairs
  case total => exact fun x _ => (pairs).total i x
  case unique => exact fun _ _ _ _ => kpair_unique_l M Z.1
  case bound =>
    intro x v hx code
    have hv := (ix v).mpr ⟨i,hi,x,hx,code⟩
    exact (law v).mpr ⟨hv,see v i x hv code⟩
  have eq : M.Equinumerous pairs X A := by
    refine ⟨f,⟨fn,fun x y v a b => (kpair_injective_l M
      ((edge x v).mp a).2 ((edge y v).mp b).2).2⟩,?_⟩
    intro v hv
    obtain ⟨vw,iv⟩ := (law v).mp hv
    obtain_dep ⟨j,_,x,hx,code⟩ := (ix v).mp vw
    have id' := same i j v iv (see v j x vw code)
    subst j
    exact ⟨x,hx,(edge x v).mpr ⟨hx,code⟩⟩
  obtain_dep ⟨g,hg⟩ := eq.symm zf pairs
  obtain_dep ⟨h,hh⟩ := eq
  exact ⟨⟨h,hh.1⟩,g,hg.1⟩

theoremₛ slices (dx : prod W D X) (I H : M.Domain) :
    ∃ J, (∀ i, M.mem i I → ∀ v d x, M.mem v W → KPair_d M v d x →
        (Entry_d M i v J ↔ Entry_d M i x H)) ∧
      ∀ i, M.mem i I → ∀ A B, (∀ v, M.mem v A ↔ M.mem v W ∧ Entry_d M i v J) →
        (∀ x, M.mem x B ↔ M.mem x X ∧ Entry_d M i x H) → prod A D B := by
  obtainₛ E,un := ⟪I ∪ W⟫
  obtainₛ J,graph,read := ⟪i,v ∈ E | ∃ d x, kpair_sat_l(v,d,x) ∧ entry_sat_l(i,x,H)⟫ using pairs
  have see i (hi : M.mem i I) v d x (hv : M.mem v W) (e : KPair_d M v d x) :
      Entry_d M i v J ↔ Entry_d M i x H := by
    constructor
    · intro iv
      obtain_dep ⟨a,y,ay,iy⟩ := ((read i v).mp iv).2.2
      exact (kpair_injective_l M ay e).2 ▸ iy
    exact fun h => (read i v).mpr ⟨(un i).mpr (.inl hi),(un v).mpr (.inr hv),d,x,e,h⟩
  refine ⟨J,see,?_⟩
  intro i hi A B ha hb v
  constructor
  · intro hv
    obtain ⟨vw,iv⟩ := (ha v).mp hv
    obtain_dep ⟨d,hd,x,hx,code⟩ := (dx v).mp vw
    exact ⟨d,hd,x,(hb x).mpr ⟨hx,(see i hi v d x vw code).mp iv⟩,code⟩
  rintro ⟨d,hd,x,hx,code⟩
  obtain ⟨xx,ix⟩ := (hb x).mp hx
  have vw := (dx v).mpr ⟨d,hd,x,xx,code⟩
  exact (ha v).mpr ⟨vw,(see i hi v d x vw code).mpr ix⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
