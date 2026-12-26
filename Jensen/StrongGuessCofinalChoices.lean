import StrongGuessSingularData

/-! # Retaining cofinally many requests

The requested lengths f(i), i < cf κ, are strictly increasing
and cofinal in κ. For each i there is a label g(i) above f(i).
Choose one request for every label in the range. These choices
are still cofinal since each proper initial part of g is bounded.
All functions are internal sets.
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


set_predicate Assign_d / assignGuess_m (f g j δ) in M :=
  ⟪(∃ i, rd_entry0_sat_l(i,j,g)) → ∃ i, rd_entry0_sat_l(i,j,g) ∧ rd_entry0_sat_l(i,δ,f)⟫

theoremₛ assignment (ctx : Context Z ω κ θ) (p : Sparse Z κ μ P f)
    (gfn : M.IsSetFunctionFromTo (pairs Z) g μ κ) :
    ∃ h, M.IsSetFunctionFromTo (pairs Z) h κ κ ∧
      ∀ j δ, Rd_entry_d j δ h → Assign_d f g j δ := by
  let I := pairs Z
  let φ : BinarySchema 2 := {code := closedₛ assignGuess_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases f (fun _ => g),fun _ => f⟩
  have read j δ : φ.denote ρ j δ ↔ Assign_d f g j δ := readₛ assignGuess_sat_l Z.1 ..
  have total (j) (_ : M.mem j κ) : ∃ δ, M.mem δ κ ∧ φ.denote ρ j δ := by
    by_cases a : ∃ i, Rd_entry_d i j g
    · obtain ⟨i,e⟩ := a
      obtain ⟨δ,b,d⟩ := p.fn.2.2 i (gfn.input_mem_of_pairMember e)
      exact ⟨δ,b,(read _ _).mpr (fun _ => ⟨i,e,d⟩)⟩
    exact ⟨ω,ctx.wk,(read _ _).mpr (fun n => (a n).elim)⟩
  obtain ⟨h,u,v⟩ := ZFC.uniformize_formula_l I ctx.choice φ ρ total
  exact ⟨h,u,fun j δ e => (read _ _).mp (v j δ e)⟩

theoremₛ Sparse.bound_prefix (p : Sparse Z κ μ P f)
    (gfn : M.IsSetFunctionFromTo (pairs Z) g μ κ) (m : M.mem a μ) :
    ∃ b, M.mem b κ ∧ ∀ i j, M.mem i a → Rd_entry_d i j g → ¬ M.mem b j := by
  let I := pairs Z
  obtainₛ (point) t, fn, read := ⟪i ∈ a ↦ j ∈ κ | rd_entry0_sat_l(i,j,g)⟫ using I
  case value =>
    intro i k
    obtain ⟨j,n,e⟩ := gfn.2.2 i (p.cf.isCardinal.1.transitive _ m _ k)
    exact ⟨j,n,e,fun _ h => gfn.1.2 _ _ _ e h⟩
  obtainₛ B, ran := ⟪ranₛ(t)⟫ using I
  obtain ⟨b,k,u⟩ := (p.cf.range_bounded_of_domain_mem Z I m fn ran).exists_bound
  refine ⟨b,k,?_⟩
  intro i j l e q
  rcases u j ((ran j).mpr ⟨i,(read _ _).mpr ⟨l,e⟩⟩) with eq|lt
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) b (eq ▸ q)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) b (((cf_lim p.cf).1.mem k).transitive _ lt _ q)

theoremₛ Sparse.cofinal_choices (p : Sparse Z κ μ P f)
    (gfn : M.IsSetFunctionFromTo (pairs Z) g μ κ)
    (large : ∀ i δ j, Rd_entry_d i δ f → Rd_entry_d i j g → M.mem δ j)
    (fn : M.IsSetFunctionFromTo (pairs Z) h κ κ)
    (pick : ∀ j δ, Rd_entry_d j δ h → Assign_d f g j δ) (m : M.mem d κ) :
    ∃ i δ j, Rd_entry_d i δ f ∧ Rd_entry_d i j g ∧ Rd_entry_d j δ h ∧ M.mem d δ := by
  obtain ⟨x,_,dx,xp⟩ := p.co.2 _ m
  obtain ⟨a,u⟩ := (p.ran x).mp xp
  have am := p.fn.input_mem_of_pairMember u
  obtain ⟨b,l,stop⟩ := p.bound_prefix gfn am
  obtain ⟨y,_,by',yp⟩ := p.co.2 _ l
  obtain ⟨t,v⟩ := (p.ran y).mp yp
  obtain ⟨j,jk,e⟩ := gfn.2.2 t (p.fn.input_mem_of_pairMember v)
  obtain ⟨δ,dk,w⟩ := fn.2.2 j jk
  obtain ⟨i,s,r⟩ := pick _ _ w ⟨t,e⟩
  refine ⟨i,δ,j,r,s,w,?_⟩
  have im := gfn.input_mem_of_pairMember s
  have ko := (cf_lim p.cf).1
  rcases p.cf.isCardinal.1.compare_eq_l Z.1 am im with eq|lt|lt
  · obtain rfl := eq
    exact p.fn.1.2 _ _ _ u r ▸ dx
  · exact (ko.mem dk).transitive _ (p.seq.isIncreasing.2 a am i im lt x δ u r) _ dx
  exact (stop _ _ lt s ((ko.mem jk).transitive _ (large _ _ _ v e) _ by')).elim

end InfinitaryCombinatorics.Jensen.StrongGuessing
