import MorassTwoSingleMotion

/-! # Composing the selected level maps

The middle coordinate is read from the same graph in all three maps.
The ordinary triangle supplies the composite, and the jump test
identifies it with the prescribed long map.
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

theoremₛ MovesOne_d.product (m₁ : MovesOne_d V P i j f) (m₂ : MovesOne_d V P j k g)
    (m₃ : MovesOne_d V P i k h) (st : Stage Z V H) (kh : M.mem k H)
    (a₀ : Arrow_d J N P) : Product_d f g h := by
  have jh := st.down kh m₂.1.1
  have ih := st.down jh m₁.1.1
  obtain ⟨_,_,ci⟩ := st.cell ih
  obtain ⟨_,_,cj⟩ := st.cell jh
  obtain ⟨_,_,ck⟩ := st.cell kh
  obtain ⟨_,d,mul⟩ := st.compose kh m₁.1 m₂.1
  have af := st.arrow jh ci cj m₁.1
  have ag := st.arrow kh cj ck m₂.1
  have at' := st.arrow kh ci ck d
  obtain ⟨_,_,ix,jy,p₀⟩ := m₁.2
  obtain ⟨_,_,_,kz,_⟩ := m₂.2
  have ob := (st.row kh ck).1
  have step := p₀.compose (m₂.read a₀ jy kz) Z af ag at' (st.row ih ci).1 (st.row jh cj).1 ob
    ((a₀.strict ix jy).mp m₁.1.1) mul
  exact step.unique (m₃.read a₀ ix kz) Z at' (st.arrow kh ci ck m₃.1) ob ▸ mul

set_predicate MotionTable_d / morassTwoMotionTable_m (V H P R) in M :=
  ⟪∀ j ∈ H, ∀ i f, Map_d(R,i,j,f) ↔ MovesOne_d(V,P,i,j,f)⟫

theoremₛ SingleMotion_d.transport (h : SingleMotion_d V H N J P)
    (st : Limit Z V H) (tab : MotionTable_d V H P R) : Transport Z V H J R := by
  refine ⟨st,h.1.2.1,h.1.2.2.1,?_,?_,?_⟩
  · intro i j m n l
    obtain ⟨_,f⟩ := h.2.2 _ m _ n l
    exact ⟨_,(tab _ (h.1.2.1 _ n) _ _).mpr f⟩
  · exact fun {_ _ _} _ n t => ((tab _ (h.1.2.1 _ n) _ _).mp t).1
  intro i j k f g u _ n l d e t
  have kh := h.1.2.1 _ l
  exact ((tab _ (h.1.2.1 _ n) _ _).mp d).product ((tab _ kh _ _).mp e)
    ((tab _ kh _ _).mp t) st.toStage kh h.1.1

end InfinitaryCombinatorics.Jensen.MorassTwo
