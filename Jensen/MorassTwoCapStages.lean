import MorassTwoCapFactor

/-! # All stages of the lifted diagram

Induct internally on the target level. A successor factors through
its predecessor, and a limit admits a factor strictly beyond the
prescribed stage. Reassociate once using vertical composition.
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

namespace CapRows
variable (ctx : CapRows Z D N U V H W K)
include ctx

theoremₛ earlier (kh : M.mem k H) (ci : Cell_d V i a A) (jr : M.mem j r)
    (l : Leg_d U i r p) (t : Leg_d U r k q) (m₀ : Vertical_d D a p q m)
    (tr : Triple_d D U i j r a) :
    ∃ f g, Leg_d U i j f ∧ Leg_d U j k g ∧ Vertical_d D a f g m := by
  have rh := ctx.st.down kh t.1
  have jh := ctx.st.down rh jr
  obtain ⟨_,_,cj⟩ := ctx.st.cell jh
  obtain ⟨_,_,cr⟩ := ctx.st.cell rh
  obtain ⟨_,_,ck⟩ := ctx.st.cell kh
  obtain ⟨_,_,u,v,d⟩ := tr.2 _ l
  obtain ⟨_,w,e⟩ := ctx.compose kh cj v t
  exact ⟨_,_,u,w,d.right_assoc m₀ e (ctx.maps jh ci cj u) (ctx.maps rh cj cr v)
    (ctx.maps kh cr ck t) (ctx.maps kh cj ck w) (ctx.st.row (ctx.st.down rh l.1) ci).1
    (ctx.st.row jh cj).1⟩

theoremₛ triangles (kh : M.mem k H) :
    ∀ j, M.mem j k → ∀ i, M.mem i j → ∀ a A, Cell_d V i a A → Triple_d D U i j k a := by
  obtainₛ X, bad := ⟪k ∈ H | ¬ (∀ j ∈ k, ∀ i ∈ j, ∀ a A, Cell_d(V,i,a,A) →
    Triple_d(D,U,i,j,k,a))⟫
  apply Classical.byContradiction
  intro fail
  obtain ⟨k',m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨k,(bad _).mpr ⟨kh,fail⟩⟩
  obtain ⟨kH,n⟩ := (bad _).mp m
  apply n
  intro j jk i ij a A ci
  refine ⟨fun _ _ p q => ctx.compose kH ci p q,?_⟩
  intro u l
  have smaller {r} (rk : M.mem r k') (jr : M.mem j r) : Triple_d D U i j r a := by
    apply Classical.byContradiction
    intro no
    exact min _ ((bad _).mpr ⟨ctx.st.down kH rk,fun h => no (h _ jr _ ij _ _ ci)⟩) rk
  rcases limit_or_next Z (ctx.st.ord.mem kH) jk with lim|⟨r,s⟩
  · obtain ⟨_,_,ck⟩ := ctx.st.cell kH
    obtain ⟨_,rk,jr,_,_,p,q,e⟩ := ctx.later ⟨ctx.st,kH,lim,ck⟩ ci ij jk l
    exact ctx.earlier kH ci jr p q e (smaller rk jr)
  rcases pred_cases Z s jk with eq|jr
  · subst r
    exact ctx.factor_last kH s ij ci l
  obtain ⟨_,_,p,q,e⟩ :=
    ctx.factor_last kH s ((ctx.st.ord.mem (ctx.st.down kH s.predecessor_mem)).transitive _ jr _ ij) ci l
  exact ctx.earlier kH ci jr p q e (smaller s.predecessor_mem jr)

theoremₛ stages : Stages_d D U H := by
  refine ⟨ctx.table.1,?_⟩
  intro k kh c C ck
  obtain ⟨_,r⟩ := ctx.old kh ck
  have row := ctx.st.row kh r
  refine ⟨row.1,row.2.1,?_,?_,?_,fun lim => ctx.limit ⟨ctx.st,kh,lim,r⟩⟩
  · intro i ik a A m ci
    obtain ⟨_,p⟩ := ctx.old (ctx.st.down kh ik) ci
    exact ctx.maps kh p r
  · intro j jk i ij a A ci
    obtain ⟨_,p⟩ := ctx.old (ctx.st.down kh (ctx.st.earlier kh jk ij)) ci
    exact ctx.triangles kh _ jk _ ij _ _ p
  intro i ik a A ci s
  obtain ⟨_,p⟩ := ctx.old (ctx.st.down kh ik) ci
  exact ctx.step kh s p r

theoremₛ upper_bound : NarrowLevels_d U H N := by
  intro i ih a A c
  obtain ⟨_,d⟩ := ctx.old ih c
  exact ctx.bound _ ih _ _ d

theoremₛ as_projection : Projection Z D N U V H :=
  ⟨ctx.rows.stage,ctx.st.ord,ctx.stages,ctx.upper_bound,ctx.projection⟩

end CapRows

end InfinitaryCombinatorics.Jensen.MorassTwo
