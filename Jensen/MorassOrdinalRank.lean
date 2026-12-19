import MorassLabelSpace
import YesMetaZFC.SetTheory.Collapse.OrdinalParameter

/-! # Numbering a subset of an ordinal

Use the existing Mostowski collapse and its ordinal bound. The
construction works for the empty row as well.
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

theoremₛ number_subset (Z : M.Models ZF) (bo : M.IsOrdinal β) (sub : M.MemberSubset X β) :
    ∃ δ j, M.IsOrdinal δ ∧ Mc_iso_d X δ j := by
  have ext : Mc_ext_d X := by
    intro a ax b bx eq
    rcases bo.compare_eq_l Z.1 (sub _ ax) (sub _ bx) with rfl|ab|ba
    · rfl
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a ((eq _ ax).mpr ab)).elim
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) b ((eq _ bx).mp ba)).elim
  obtain ⟨δ,j,tr,g,_⟩ := mc_collapse_l (ZF.models_kpi_l Z) ext
  refine ⟨δ,j,KP.ordinal_of_transitive_l (ZF.modelsKP Z) tr ?_,g⟩
  intro y yd
  obtain ⟨x,e⟩ := g.onto _ yd
  exact Transitions.ordinal_image (ZF.modelsKP Z) g tr e (bo.mem (sub _ (g.function.bound_l e).1))

theoremₛ numbered_below (Z : M.Models ZF) (bo : M.IsOrdinal β)
    (sub : M.MemberSubset X β) (od : M.IsOrdinal δ) (iso : Mc_iso_d X δ j) :
    M.MemberSubset δ β := by
  have k := ZF.models_kpi_l Z
  intro y yd
  obtain ⟨x,e⟩ := iso.onto _ yd
  have xb := sub _ (iso.function.bound_l e).1
  have o := bo.mem xb
  have le := (mc_value_ordinal_bound_l k o (iso.toMc_map_d.canonical_l k od.transitive e)).2
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (od.mem yd) o with eq|m|m
  · exact eq.symm ▸ xb
  · exact bo.transitive _ xb _ m
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (le _ m)).elim

theoremₛ numbered_small (base : Base Z ω κ) (small : Few_d (pairs Z) κ X)
    (od : M.IsOrdinal δ) (iso : Mc_iso_d X δ j) : M.mem δ κ :=
  (small.subsize (ZFC.surjection_bound_l (pairs Z) base.choice
    (fn0_function_l (ZF.modelsKP Z) iso.function)
    (fun _ m => (iso.onto _ m).imp fun _ a => ⟨(iso.function.bound_l a).1,a⟩))).below
      base.reg.isCardinal od

theoremₛ restrict_copy (Z : M.Models ZF) (iso : Mc_iso_d Y P j)
    (cp : Copies_d j X Q) :
    ∃ k, Mc_iso_d X Q k ∧ ∀ x y, Rd_entry_d x y k ↔ M.mem x X ∧ Rd_entry_d x y j := by
  let I := pairs Z
  obtainₛ k, fn, r := ⟪x ∈ X ↦ y ∈ Q | rd_entry0_sat_l(x,y,j)⟫ using I
  case total =>
    intro x m
    obtain ⟨y,_,e⟩ := cp.1 x m
    exact ⟨y,e⟩
  case bound => exact fun _ _ m e => (cp.at_edge iso e).mp m
  case unique => exact fun _ _ _ _ => Transitions.value_unique iso.function
  refine ⟨k,⟨⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_,?_⟩,?_⟩,r⟩
  · intro y m
    obtain ⟨x,n,e⟩ := cp.2 y m
    exact ⟨x,(r _ _).mpr ⟨n,e⟩⟩
  · exact fun _ _ _ _ a b => iso.member _ _ _ _ ((r _ _).mp a).2 ((r _ _).mp b).2
  exact fun _ _ _ a b => iso.injective _ _ _ ((r _ _).mp a).2 ((r _ _).mp b).2

end InfinitaryCombinatorics.Jensen.Morass
