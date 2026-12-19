import MorassActiveFamily

/-! # Recording witnesses in the generating hulls

Monotone demands on the hulls admit a common stage. A collapse
which lands in the carrier contributes only its target and the
image of a finite parameter.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

structure SeedLadder (Z : M.Models ZF) (ω κ U B W s p : M.Domain) : Prop where
  base : Base Z ω κ
  src : SparseBasis Z ω U B W s
  tr : M.TransitiveSet U
  gen : Generates_d (pairs Z) ω U B s κ p

set_predicate CarriesReduction_d / carriesReduction_m (U H q Y) in M :=
  ⟪∀ V ∈ U, ∀ j m, Formula.satisfies_isTransitive_iff(V) →
    Transitions.iso_sat(H,V,j) → Copies_d(j,q,m) → V ∈ Y ∧ Incl_d(m,Y)⟫

set_predicate Supplies_d / suppliesMorass_m (U X H q Y) in M :=
  ⟪CarriesReduction_d(U,H,q,Y) ∧ ∀ c ∈ X, Caps_d(c,U,H) → Caps_d(c,Y,H)⟫

theoremₛ Supplies_d.mono (h : Supplies_d U X H q Y) (sub : M.MemberSubset Y P) :
    Supplies_d U X H q P := by
  constructor
  · intro V vu j m tv iso cp
    obtain ⟨vy,my⟩ := h.1 _ vu j m tv iso cp
    exact ⟨sub _ vy,sub_comp my sub⟩
  intro c cx cap
  obtain ⟨b,bc,by',g⟩ := h.2 c cx cap
  exact ⟨b,bc,sub _ by',g⟩

namespace SeedLadder
variable (lad : SeedLadder Z ω κ U B W s p)
include lad

theoremₛ at_seed (ik : M.mem i κ) : ∃ Y, Hull_d U B s i p p Y := by
  have g := lad.gen.2.2.1
  exact lad.src.hull (sub_comp (lad.base.ord.transitive _ ik) g.1) g.2.1 g.2.1

theoremₛ brings (fq : Finite_d (pairs Z) ω q) (H : M.Domain) :
    ∃ i, M.mem i κ ∧ ∀ Y, Hull_d U B s i p p Y → CarriesReduction_d U H q Y := by
  classical
  by_cases ex : ∃ V j m, M.mem V U ∧ M.TransitiveSet V ∧ Mc_iso_d H V j ∧ Copies_d j q m
  · obtain ⟨V,j,m,vu,tv,iso,cp⟩ := ex
    obtainₛ Q, add := ⟪m ∪ {V}⟫
    have mu := sub_comp (cp.right iso) (lad.tr _ vu)
    have qu : M.MemberSubset Q U := fun z a => ((add _).mp a).elim (mu _) (fun e => e.symm ▸ vu)
    have fm := cp.finite Z lad.base.hw iso fq
    have f := ZF.finite_insert_l (pairs Z) Z lad.base.hw fm add
    obtain ⟨i,ik,X,h,qx⟩ := lad.src.initial_capture lad.base.lim lad.gen.2 f qu
    refine ⟨i,ik,?_⟩
    intro Y g V' _ j' m' tv' iso' cp'
    obtain rfl := h.unique Z g
    obtain ⟨rfl,rfl⟩ := mc_map_unique_l (ZF.models_kpi_l Z)
      iso.toMc_map_d iso'.toMc_map_d tv tv'
    obtain rfl := cp.unique Z iso cp'
    exact ⟨qx _ ((add _).mpr (.inr rfl)),fun z a => qx _ ((add _).mpr (.inl a))⟩
  exact ⟨ω,lad.base.wk,fun _ _ _ vu _ _ tv iso cp => (ex ⟨_,_,_,vu,tv,iso,cp⟩).elim⟩

theoremₛ supplies (small : Few_d (pairs Z) κ X)
    (fq : Finite_d (pairs Z) ω q) (H : M.Domain) :
    ∃ i, M.mem i κ ∧ ∀ Y, Hull_d U B s i p p Y → Supplies_d U X H q Y := by
  let I := pairs Z
  have base := lad.base
  obtainₛ T, un := ⟪X ∪ κ⟫
  obtainₛ R, _rel, read := ⟪c, i ∈ T | ∀ Y, Hull_d(U,B,s,i,p,p,Y) →
    Caps_d(c,U,H) → Caps_d(c,Y,H)⟫ using I
  obtain ⟨a,ak,all⟩ := base.stage_of_table un read small (by
    intro c _
    by_cases cap : Caps_d c U H
    · obtain ⟨b,bc,bu,g⟩ := cap
      obtain ⟨i,ik,Y,h,by'⟩ := lad.src.initial_point base.lim lad.gen.2 bu
      exact ⟨i,ik,fun _ k _ => ⟨b,bc,h.seed_mono k (sub_id _) _ by',g⟩⟩
    exact ⟨ω,base.wk,fun _ _ m => (cap m).elim⟩) (by
    intro c _ i ik j jk ij h Y k m
    obtain ⟨_,g⟩ := lad.at_seed ik
    obtain ⟨b,bc,bx,f⟩ := h _ g m
    exact ⟨b,bc,g.seed_mono k ((base.ord.mem jk).transitive _ ij) _ bx,f⟩)
  obtain ⟨b,bk,r⟩ := lad.brings fq H
  obtain ⟨i,ik,ai,bi⟩ := higher Z base.lim ak bk
  obtain ⟨_,a'⟩ := lad.at_seed ak
  obtain ⟨_,b'⟩ := lad.at_seed bk
  refine ⟨i,ik,?_⟩
  intro Y k
  have sb := b'.seed_mono k ((base.ord.mem ik).transitive _ bi)
  constructor
  · intro V v j m tv iso cp
    obtain ⟨vx,sub⟩ := r _ b' _ v _ _ tv iso cp
    exact ⟨sb _ vx,sub_comp sub sb⟩
  intro c cx cap
  obtain ⟨d,dc,dx,g⟩ := all _ cx _ a' cap
  exact ⟨d,dc,a'.seed_mono k ((base.ord.mem ik).transitive _ ai) _ dx,g⟩

end SeedLadder

end InfinitaryCombinatorics.Jensen.Morass
