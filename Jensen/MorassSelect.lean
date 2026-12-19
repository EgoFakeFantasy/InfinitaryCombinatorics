import MorassSuccessorStep

/-! # Internal recursion with a multivalued rule on bounded histories

Choose one legal output for each history, then apply the same
transfinite recursion theorem as for square compression. Neither the
choice function nor the sequence is external to the model.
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

set_predicate Pick_d / pickRow_m (G F z) in M :=
  ⟪rd_entry0_sat_l(F,z,G)⟫

theoremₛ select_sequence (Z : M.Models ZF) (H : M.Models ZFC)
    {n : Nat} (φ : BinarySchema n) (ρ : Env M n) (o : M.IsOrdinal h)
    (total : ∀ F, ∃ z, M.mem z U ∧ φ.denote ρ F z) :
    ∃ D, M.IsSetFunctionFromTo (pairs Z) D h U ∧
      ∀ j z, Rd_entry_d j z D → ∃ F, M.IsRestrictionOf (pairs Z) F D j ∧ φ.denote ρ F z := by
  let I := pairs Z
  obtainₛ C, cart := ⟪h × U⟫ using I
  obtainₛ X, pow := ⟪𝒫(C)⟫
  obtain ⟨G,fn,ch⟩ := ZFC.uniformize_formula_l I H φ ρ (X := X) (Y := U)
    (fun F _ => total F)
  let σ : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  let ψ : BinarySchema 1 := {code := closedₛ pickRow_m (.bound 2) (.bound 1) .newest}
  have read F z : ψ.denote σ F z ↔ Pick_d G F z :=
    readₛ pickRow_sat_l Z.1 ..
  have mem {F} (below : M.IsSequenceInBelow I F h U) : M.mem F X := by
    obtain ⟨_,j,jh,_,f⟩ := below
    apply (pow F).mpr
    intro t m
    obtain ⟨x,xj,y,yu,k⟩ := (fn0_of_function_l (ZF.modelsKP Z) f).1 t m
    exact (cart _).mpr ⟨x,o.transitive _ jh _ xj,y,yu,k⟩
  obtain ⟨D,run⟩ := ZF.recursiveSequenceIn_exists Z I σ ψ o o (Or.inl rfl)
    (fun F b => by
      obtain ⟨z,_,e⟩ := fn.2.2 F (mem b)
      exact ⟨z,(read _ _).mpr e,fun y a => fn.1.2 F y z ((read _ _).mp a) e⟩)
    (fun _ _ _ a => fn.output_mem_of_pairMember ((read _ _).mp a))
  refine ⟨D,run.1.2,?_⟩
  intro j z e
  obtain ⟨F,r,a⟩ := run.2 j (run.1.2.input_mem_of_pairMember e) z e
  exact ⟨F,r,ch F z ((read _ _).mp a)⟩

end InfinitaryCombinatorics.Jensen.Morass
