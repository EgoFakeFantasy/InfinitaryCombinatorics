import MorassTwoTagStep

/-! # A coherent table from local arrows with stable labels

At each pair of stages one witnessed step suffices. Separate exactly the
eligible steps from the original rows. Since a product is itself eligible,
uniqueness forces coherence without a choice of maps at all pairs.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate TagTable_d / morassTwoTagTable_m (V H G R) in M :=
  ⟪∀ j ∈ H, ∀ i f, Map_d(R,i,j,f) ↔ TagStep_d(V,G,i,j,f)⟫

set_predicate TagRow_d / morassTwoTagRow_m (V G j A) in M :=
  ⟪∀ t, t ∈ A ↔ ∃ i f, kpair_sat_l(t,i,f) ∧ TagStep_d(V,G,i,j,f)⟫

theoremₛ tag_table (st : Stage Z V H) (G : M.Domain) : ∃ R, TagTable_d V H G R := by
  let I := pairs Z
  obtainₛ X, _range, R, fn, graph := ⟪j ∈ H ↦ z |
    ∃ A, kpair_sat_l(z,A,A) ∧ TagRow_d(V,G,j,A)⟫ using I
  case total =>
    intro j jh
    obtain ⟨_,C,cj⟩ := st.cell jh
    obtainₛ A, read := ⟪t ∈ C | ∃ i f, kpair_sat_l(t,i,f) ∧ TagStep_d(V,G,i,j,f)⟫
    obtain ⟨z,k⟩ := I.total A A
    exact ⟨z,A,k,selected_row st jh cj (fun i f => TagStep_d V G i j f)
      (fun _ _ h => h.1) read⟩
  case unique =>
    rintro _ _ _ _ ⟨A,d,r⟩ ⟨B,e,s⟩
    obtain rfl := Z.1.eq_of_same_members A B fun t => (r t).trans (s t).symm
    exact kpair_unique_l M Z.1 d e
  exact ⟨R,selected_legs Z (TagStep_d V G) (fun _ _ _ h => h.1.1)
    (fun _ m => by obtain ⟨_,_,a⟩ := fn.2.2 _ m; exact ⟨_,a⟩)
    (fun _ _ a => ((graph _ _).mp a).2)⟩

theoremₛ TagBasis_d.transport (h : TagBasis_d V H J α G)
    (st : Limit Z V H) (tab : TagTable_d V H G R) : Transport Z V H J R := by
  refine ⟨st,h.2.1,h.2.2.1,?_,?_,?_⟩
  · intro i j a b l
    obtain ⟨_,p⟩ := h.2.2.2.2.2 _ a _ b l
    exact ⟨_,(tab _ (h.2.1 _ b) _ _).mpr p⟩
  · exact fun {_ _ _} _ b t => ((tab _ (h.2.1 _ b) _ _).mp t).1
  intro i j k f g u _ b c d e t
  have kh := h.2.1 _ c
  have p := (tab _ (h.2.1 _ b) _ _).mp d
  have q := (tab _ kh _ _).mp e
  obtain ⟨_,a,mul⟩ := st.compose kh p.1 q.1
  exact h.unique st.toStage c (p.compose q st.toStage kh a mul) ((tab _ kh _ _).mp t) ▸ mul

theoremₛ TagBasis_d.guide (h : TagBasis_d V H J α G)
    (tab : TagTable_d V H G R) : OrderGuide_d V J R α G :=
  ⟨h.1,h.2.2.2.1,h.2.2.2.2.1,fun _ _ _ b _ t z _ _ c xy =>
    (((tab _ (h.2.1 _ b) _ _).mp t).2.1 _ _ xy z).mp c,
    fun _ _ _ b _ t => ((tab _ (h.2.1 _ b) _ _).mp t).2.2⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
