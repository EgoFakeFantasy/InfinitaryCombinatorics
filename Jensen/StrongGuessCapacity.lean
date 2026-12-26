import StrongGuessMeets
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-! # A single capacity for cofinally many points

At regular κ every slot used on a small row lies below some
common bound. At singular κ, if each initial segment of slots
only covered a bounded part of the row, cf κ such bounds would
be cofinal in z. This contradicts cf κ < cf z.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate Ceiling_d / ceilingGuess_m (f C h i b) in M :=
  ⟪∀ j, rd_entry0_sat_l(i,j,h) → ∀ x ∈ C, (∃ v ∈ j, rd_entry0_sat_l(x,v,f)) → ¬ b ∈ x⟫

theoremₛ singular_capacity (ctx : Context Z ω κ θ) (c : Oc_club_d z C)
    (a : M.IsCofinality (pairs Z) μ κ) (b : M.IsCofinality (pairs Z) ν z)
    (m : M.mem μ ν) (fn : M.IsSetFunctionFromTo (pairs Z) f C κ) :
    ∃ j A, M.mem j κ ∧ M.MemberSubset A C ∧ Oc_acc_d A z ∧
      ∀ x, M.mem x A → ∃ v, M.mem v j ∧ Rd_entry_d x v f := by
  let I := pairs Z
  obtain ⟨h,s⟩ := a.hasCofinalSequence
  let φ : BinarySchema 3 := {code := closedₛ ceilingGuess_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 3 := (⟨fun _ => f,fun _ => f⟩ : Env M 1) |>.push C |>.push h
  have read i y : φ.denote ρ i y ↔ Ceiling_d f C h i y := readₛ ceilingGuess_sat_l Z.1 ..
  apply Classical.byContradiction
  intro no
  have total (i) (k : M.mem i μ) : ∃ y, M.mem y z ∧ φ.denote ρ i y := by
    obtain ⟨j,jk,e⟩ := s.isSetFunctionFromTo.2.2 _ k
    obtainₛ A, t := ⟪x ∈ C | ∃ v ∈ j, rd_entry0_sat_l(x,v,f)⟫
    have sub : M.MemberSubset A C := fun _ g => ((t _).mp g).1
    have bad : ¬ Oc_acc_d A z := fun p =>
      no ⟨j,A,jk,sub,p,fun _ g => ((t _).mp g).2⟩
    obtain ⟨y,l,u⟩ := bounded_marks (cf_lim b) (fun _ g => c.1.1 _ (sub _ g)) bad
    refine ⟨y,l,(read _ _).mpr ?_⟩
    intro j' d x g q
    obtain rfl := s.isSetFunctionFromTo.1.2 _ _ _ e d
    exact u x ((t _).mpr ⟨g,q⟩)
  obtain ⟨G,g,pick⟩ := ZFC.uniformize_formula_l I ctx.choice φ ρ total
  obtainₛ R, ran := ⟪ranₛ(G)⟫ using I
  obtain ⟨y,l,upper⟩ := (b.range_bounded_of_domain_mem Z I m g ran).exists_bound
  obtain ⟨x,k,yx⟩ := c.2 _ l
  obtain ⟨v,vk,xv⟩ := fn.2.2 _ k
  obtain ⟨P,p,t⟩ := s.isLimit.2.2
  obtain ⟨j,jp,vj⟩ := (t v).mp vk
  obtain ⟨i,e⟩ := (p _).mp jp
  obtain ⟨w,_,d⟩ := g.2.2 _ (s.isSetFunctionFromTo.input_mem_of_pairMember e)
  apply (read i w).mp (pick i w d) j e x k ⟨v,vj,xv⟩
  rcases upper w ((ran _).mpr ⟨i,d⟩) with eq|wy
  · exact eq.symm ▸ yx
  exact ((cf_lim b).1.mem (c.1.1 _ k)).transitive _ yx _ wy

theoremₛ Rich_d.select (rich : Rich_d (pairs Z) κ δ z C)
    (ctx : Context Z ω κ θ) (l : M.IsLimitOrdinal z) (c : Oc_club_d z C)
    (fn : M.IsSetFunctionFromTo (pairs Z) f C κ) :
    ∃ j A, M.mem j κ ∧ M.MemberSubset A C ∧ Oc_acc_d A z ∧
      Long_d (pairs Z) δ A ∧ ∀ x, M.mem x A → ∃ v, M.mem v j ∧ Rd_entry_d x v f := by
  rcases rich with ⟨⟨_,ik,small⟩,⟨reg,len⟩|⟨μ,ν,a,b,m,d⟩⟩
  · obtain ⟨j,k,g⟩ := ZF.ord_range_bound_l (pairs Z) Z reg ik small fn
    exact ⟨j,C,k,fun _ h => h,club_acc l c,len,g.2.2⟩
  obtain ⟨j,A,k,u,p,t⟩ := singular_capacity ctx c a b m fn
  exact ⟨j,A,k,u,p,cf_long b (fun _ h => c.1.1 _ (u _ h)) p d,t⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
