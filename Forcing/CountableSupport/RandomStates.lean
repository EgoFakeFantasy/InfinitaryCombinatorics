import RandomFlags

/-! Positions record a splitting node, its tree and the current list of tests. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

variable (M : Structure.{u}) in
set_predicate Tag_d / tag_m (z t p h) in M :=
  ⟪∃ y, kpair_sat_l(z,y,h) ∧ kpair_sat_l(y,t,p)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Position_d / position_m (w A Q z) in M using I :=
  ⟪∃ t, ∃ p ∈ A, ∃ h, tag_sat_l(z,t,p,h) ∧ t ∈ p ∧
    Miller.split_sat_l(w,p,t) ∧ flags_sat_l(w,Q,h)⟫

set_predicate Arena_d / arena_m (w A Q D) in M using I :=
  ⟪∀ z, z ∈ D ↔ Position_d(w,A,Q,z)⟫
end

theorem tag_eq (a : Tag_d M z t p h) (b : Tag_d M z s q g) : t = s ∧ p = q ∧ h = g := by
  obtain_dep ⟨x,zx,tx⟩ := a
  obtain_dep ⟨y,zy,sy⟩ := b
  obtain ⟨rfl,hg⟩ := kpair_injective_l M zx zy
  exact ⟨(kpair_injective_l M tx sy).1,(kpair_injective_l M tx sy).2,hg⟩

include Z in
theorem tag_unique (a : Tag_d M z t p h) (b : Tag_d M y t p h) : z = y := by
  obtain_dep ⟨u,zu,tu⟩ := a
  obtain_dep ⟨v,yv,tv⟩ := b
  exact kpair_unique_l M Z.1 zu ((kpair_unique_l M Z.1 tv tu) ▸ yv)

include Z in
theorem tag (t p h : M.Domain) : ∃ z, Tag_d M z t p h := by
  obtain_dep ⟨a,ta⟩ := (pairs).total t p
  obtain_dep ⟨z,za⟩ := (pairs).total a h
  exact ⟨z,a,za,ta⟩

theorem data (space : Arena_d pairs w A Q D) (hz : M.mem z D) (a : Tag_d M z t p h) :
    M.mem p A ∧ M.mem t p ∧ Miller.Split_d pairs w p t ∧ Flags_d pairs w Q h := by
  obtain_dep ⟨s,q,hq,g,b,r⟩ := (space z).mp hz
  obtain ⟨rfl,rfl,rfl⟩ := tag_eq a b
  exact ⟨hq,r⟩

theoremₛ arena (hw : M.IsOmega w) (m : Miller.Poset_d pairs w B R S)
    (sub : M.MemberSubset A B) (Q : M.Domain) : ∃ D, Arena_d pairs w A Q D := by
  obtainₛ U,u := ⟪S × A⟫ using pairs
  obtainₛ V,v := ⟪w × Q⟫ using pairs
  obtainₛ W,b := ⟪𝒫(V)⟫
  obtainₛ Y,y := ⟪U × W⟫ using pairs
  obtainₛ D,cut := ⟪z ∈ Y | position_sat_l(w,A,Q,z)⟫ using pairs
  refine ⟨D,fun z => (cut z).trans ⟨And.right,fun pos => ⟨?_,pos⟩⟩⟩
  obtain_dep ⟨t,p,hp,h,⟨a,za,ta⟩,tp,_,l,hl,fh⟩ := pos
  have ts := ((m.2.1 p).mp (sub p hp)).1.1 t tp
  refine (y z).mpr ⟨a,(u a).mpr ⟨t,ts,p,hp,ta⟩,h,(b h).mpr ?_,za⟩
  intro c hc
  obtain_dep ⟨j,H,tag'⟩ := fh.1.1 c hc
  have e : ent j H h := ⟨c,tag',hc⟩
  exact (v c).mpr ⟨j,(hw.isOrdinal kp).transitive l hl j (fh.input_mem_of_pairMember e),
    H,fh.output_mem_of_pairMember e,tag'⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
