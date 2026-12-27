import MorassTwoSingleEnd

/-! # Selecting the arrow determined by persistent labels

The labels in a row can form any subset of an ordinal. A step preserves
and reflects labels on its image. New labels may appear off the image.
A step can jump only at a labelled point, but need not jump at every one.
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

set_predicate TagStep_d / morassTwoTagStep_m (V G i j f) in M :=
  ⟪Map_d(V,i,j,f) ∧
    (∀ x y, rd_entry0_sat_l(x,y,f) → ∀ z, Cell_d(G,i,z,x) ↔ Cell_d(G,j,z,y)) ∧
    ∀ x, ArrowGap_d(f,x) → ∃ z, Cell_d(G,i,z,x)⟫

set_predicate TagBasis_d / morassTwoTagBasis_m (V H J α G) in M :=
  ⟪Formula.satisfies_isOrdinal_iff(α) ∧ (∀ i ∈ J, i ∈ H) ∧
    (∀ l ∈ H, ∃ i ∈ J, l ∈ i) ∧
    (∀ i ∈ J, ∀ z x, Cell_d(G,i,z,x) → z ∈ α ∧ Pt_d(V,i,x)) ∧
    (∀ i ∈ J, ∀ z x l y, Cell_d(G,i,z,x) → Cell_d(G,i,l,y) → (z ∈ l ↔ x ∈ y)) ∧
    ∀ i ∈ J, ∀ j ∈ J, i ∈ j → ∃ f, TagStep_d(V,G,i,j,f)⟫

theoremₛ TagStep_d.compose (p₀ : TagStep_d V G i j f) (p₁ : TagStep_d V G j k g)
    (st : Stage Z V H) (kh : M.mem k H) (m : Map_d V i k h) (mul : Product_d f g h) :
    TagStep_d V G i k h := by
  have jh := st.down kh p₁.1.1
  obtain ⟨_,_,ci⟩ := st.cell (st.down jh p₀.1.1)
  obtain ⟨_,_,cj⟩ := st.cell jh
  obtain ⟨_,_,ck⟩ := st.cell kh
  refine ⟨m,?_,?_⟩
  · intro x y xy l
    obtain ⟨_,a,b⟩ := st.mid kh p₀.1 p₁.1 m mul xy
    exact (p₀.2.1 _ _ a l).trans (p₁.2.1 _ _ b l)
  intro x gap
  obtain ⟨_,e,_⟩ := id gap
  obtain ⟨_,a,_⟩ := st.mid kh p₀.1 p₁.1 m mul e
  rcases gap.factors Z (st.arrow jh ci cj p₀.1) (st.arrow kh cj ck p₁.1)
    (st.arrow kh ci ck m) (st.row kh ck).1 mul a with t|t
  · exact p₀.2.2 _ t
  obtain ⟨l,c⟩ := p₁.2.2 _ t
  exact ⟨l,(p₀.2.1 _ _ a _).mpr c⟩

theoremₛ TagBasis_d.unique (B₀ : TagBasis_d V H J α G)
    (st : Stage Z V H) (a₀ : M.mem j J)
    (p₀ : TagStep_d V G i j f) (p₁ : TagStep_d V G i j g) : f = g := by
  have jh := B₀.2.1 _ a₀
  obtain ⟨a,_,ci⟩ := st.cell (st.down jh p₀.1.1)
  obtain ⟨b,_,cj⟩ := st.cell jh
  have af := st.arrow jh ci cj p₀.1
  have ag := st.arrow jh ci cj p₁.1
  have ob := (st.row jh cj).1
  have common {f g} (p : TagStep_d V G i j f) (q : TagStep_d V G i j g)
      (r : Arrow_d a b f) (s : Arrow_d a b g) (x) (gap : ArrowGap_d f x) :
      ∃ y, Rd_entry_d x y f ∧ Rd_entry_d x y g := by
    obtain ⟨l,c⟩ := p.2.2 _ gap
    obtain ⟨y,xy,_⟩ := id gap
    obtain ⟨z,xz⟩ := s.get (r.fn.bound_l xy).1
    have d := (p.2.1 _ _ xy _).mp c
    have e := (q.2.1 _ _ xz _).mp c
    have ir := KP.mem_irrefl_d (ZF.modelsKP Z) l
    rcases ob.compare_eq_l Z.1 (r.fn.bound_l xy).2 (s.fn.bound_l xz).2 with rfl|m|m
    · exact ⟨_,xy,xz⟩
    · exact (ir ((B₀.2.2.2.2.1 _ a₀ _ _ _ _ d e).mpr m)).elim
    exact (ir ((B₀.2.2.2.2.1 _ a₀ _ _ _ _ e d).mpr m)).elim
  apply graph_eq Z af.fn ag.fn
  intro x y z xy xz
  rcases ob.compare_eq_l Z.1 (af.fn.bound_l xy).2 (ag.fn.bound_l xz).2 with e|e|e
  · exact e
  · exact (no_drop_at_gaps ag Z af ob (common p₁ p₀ ag af) xz xy e).elim
  exact (no_drop_at_gaps af Z ag ob (common p₀ p₁ af ag) xy xz e).elim

end InfinitaryCombinatorics.Jensen.MorassTwo
