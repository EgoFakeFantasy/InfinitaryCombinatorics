import Formalizations.UniversalNull.TrackGrid
import Formalizations.UniversalNull.TrackTail

/-! Partition a separated clopen region without any external
enumeration of the coordinates or the finite words. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (fe : Finite_d pairs w E)
    (index : TapeIndex_d M w E J)

include Z in
theoremₛ grid_unique (one : GridBlock_d M w P E J n u I)
    (two : GridBlock_d M w P E J n v H) (xi : M.mem x I) (xh : M.mem x H) : I = H := by
  have ux := ((one x).mp xi).2
  have vx := ((two x).mp xh).2
  apply Z.1.eq_of_same_members
  intro y
  rw [one y,two y]
  apply and_congr Iff.rfl
  exact ⟨fun uy c hc i hi k ik => (vx c hc i hi k ik).trans
      ((ux c hc i hi k ik).symm.trans (uy c hc i hi k ik)),
    fun vy c hc i hi k ik => (ux c hc i hi k ik).trans
      ((vx c hc i hi k ik).symm.trans (vy c hc i hi k ik))⟩

include hw py fe index in
theoremₛ box_partition (cu : Clopen_d M w P U) (ne : ∃ u, M.mem u U)
    (hm : M.mem m w) (sep : ∀ u, M.mem u U → SeparatedTapes_d M w E J m u) :
    ∃ H, fin H ∧ (∀ I, M.mem I H → Clopen_d M w P I) ∧
      (∀ I A x, M.mem I H → M.mem A H → M.mem x I → M.mem x A → I = A) ∧
      M.IsUnionOf U H ∧ (∃ I, M.mem I H) ∧
      ∀ I, M.mem I H → M.MemberSubset I U ∧ (∃ x, M.mem x I) ∧
        ∃ Q, CellRow_d pairs w P E Q ∧ TrackBox_d M w P J Q I := by
  obtain_dep ⟨d,hd,dec⟩ := cu.2
  obtain_dep ⟨l,hl,bound⟩ := unpack_bound Z hw index hd
  obtain_dep ⟨n,hn,mn,ln⟩ := join_nat Z hw hm hl
  obtain_dep ⟨r,hr,up⟩ := tracks_bound Z hw fe index hn
  obtainₛ D',pd := ⟪𝒫(P)⟫
  obtainₛ H,cut := ⟪I ∈ D' | ∃ u ∈ U, gridBlock_sat_l(w,P,E,J,n,u,I)⟫
  have bounded I (hi : M.mem I H) : M.MemberSubset I P ∧ Decided_d M P I r := by
    obtain_dep ⟨ip,u,_,grid⟩ := (cut I).mp hi
    refine ⟨(pd I).mp ip,?_⟩
    intro x hx y hy ag
    have eq := ((grid x).mp hx).2
    exact (grid y).mpr ⟨hy,fun c hc i hi k ik =>
      (eq c hc i hi k ik).trans (ag k (up c hc i hi k ik))⟩
  have inside I (hi : M.mem I H) : M.MemberSubset I U := by
    obtain_dep ⟨_,u,hu,grid⟩ := (cut I).mp hi
    intro x hx
    obtain ⟨xp,eq⟩ := (grid x).mp hx
    refine dec u hu x xp ?_
    intro k hk
    obtain_dep ⟨c,hc,i,_,ik⟩ := index.2.2.2 k ((hw.isOrdinal kp).transitive d hd k hk)
    exact eq c hc i (ln i (bound k hk c i ik)) k ik
  have center u (hu : M.mem u U) I (grid : GridBlock_d M w P E J n u I) : M.mem u I :=
    (grid u).mpr ⟨cu.1 u hu,fun _ _ _ _ _ _ => Iff.rfl⟩
  have cover u (hu : M.mem u U) : ∃ I, M.mem I H ∧ M.mem u I := by
    obtain_dep ⟨I,grid⟩ := grid_block Z w P E J n u
    exact ⟨I,(cut I).mpr ⟨(pd I).mpr (fun x hx => ((grid x).mp hx).1),u,hu,grid⟩,center u hu I grid⟩
  refine ⟨H,CantorMass.finite_level Z hw py hr bounded,fun I hi =>
    ⟨(bounded I hi).1,r,hr,(bounded I hi).2⟩,?_,?_,?_,?_⟩
  · intro I A x hi ha xi xa
    obtain_dep ⟨_,_,_,one⟩ := (cut I).mp hi
    obtain_dep ⟨_,_,_,two⟩ := (cut A).mp ha
    exact grid_unique Z one two xi xa
  · exact fun x => ⟨cover x,fun h => h.elim fun I t => inside I t.1 x t.2⟩
  · obtain_dep ⟨u,hu⟩ := ne
    obtain_dep ⟨I,hi,_⟩ := cover u hu
    exact ⟨I,hi⟩
  intro I hi
  obtain_dep ⟨_,u,hu,grid⟩ := (cut I).mp hi
  have ok : SeparatedTapes_d M w E J n u :=
    fun c hc d hd h => sep u hu c hc d hd (collision_mono mn h)
  exact ⟨inside I hi,⟨u,center u hu I grid⟩,grid_row Z hw py index hn ok grid⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
