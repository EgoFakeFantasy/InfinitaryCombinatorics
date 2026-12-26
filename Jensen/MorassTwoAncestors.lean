import MorassBranching

/-! # Paths below a limit row

Each point in a limit row gives a path on the earlier rows. The
order on that row is respected by the ray relation on paths, because
two points can be reached along one arrow. All paths are sets in
the original structure, including at nonstandard limit ordinals.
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


set_predicate Ancestors_d / morassTwoAncestors_m (D θ z p) in M :=
  ⟪Path_d(D,θ,p) ∧ ∀ i x, rd_entry0_sat_l(i,x,p) → Edge_d(D,i,x,θ,z)⟫

namespace Ancestors_d

theoremₛ make (st : Stage Z D H) (th : M.mem θ H) (lab : Pt_d D θ z) :
    ∃ p, Ancestors_d D θ z p := by
  let I := pairs Z
  obtain ⟨W,b⟩ := path_bound Z D
  obtainₛ (point) p, fn, r := ⟪i ∈ θ ↦ x ∈ W | Edge_d(D,i,x,θ,z)⟫ using I
  case value =>
    intro i it
    obtain ⟨x,e⟩ := st.reaches th _ it _ lab
    exact ⟨x,b _ _ (st.pts th e).1,e,fun _ => st.uniq th e⟩
  have climbs {i x} (ix : Rd_entry_d i x p) : Edge_d D i x θ z := ((r _ _).mp ix).2
  exact ⟨p,⟨⟨W,fn0_of_function_l (ZF.modelsKP Z) fn⟩,fun _ _ ix =>
    (st.pts th (climbs ix)).1,fun _ _ _ _ ij ix jy =>
    st.branch th ij (climbs ix) (climbs jy)⟩,fun _ _ => climbs⟩

theoremₛ eq (hp : Ancestors_d D θ z p) (hq : Ancestors_d D θ z q)
    (st : Stage Z D H) (th : M.mem θ H) : p = q :=
  hp.1.ext Z hq.1 fun _ _ _ m n => st.uniq th (hp.2 _ _ m) (hq.2 _ _ n)

theoremₛ hit (hp : Ancestors_d D θ z p) (st : Stage Z D H)
    (th : M.mem θ H) (e : Edge_d D i x θ z) : Rd_entry_d i x p := by
  obtain ⟨_,l⟩ := hp.1.get e.lt
  exact st.uniq th (hp.2 _ _ l) e ▸ l

theoremₛ ray (hp : Ancestors_d D θ z p) (hq : Ancestors_d D θ c q)
    (st : Stage Z D H) (th : M.mem θ H) (zc : M.mem z c)
    (r : Rect_d D i x a θ z c) : Ray_d D p q i x a := by
  refine ⟨hp.hit st th r.left,hq.hit st th r.right,(st.rect_le th r).mpr zc,?_⟩
  intro j y b ij jy jb
  obtain ⟨_,_,s,t⟩ := st.rect_chain th ij (hp.1.idx jy) r
  obtain rfl := st.uniq th t.left (hp.2 _ _ jy)
  obtain rfl := st.uniq th t.right (hq.2 _ _ jb)
  exact s

theoremₛ common (st : Stage Z D H) (th : M.mem θ H) (lim : M.IsLimitOrdinal θ)
    (it : M.mem i θ) (a₀ : Pt_d D θ z) (b₀ : Pt_d D θ c) :
    ∃ j, M.mem i j ∧ ∃ x a, Rect_d D j x a θ z c := by
  obtain ⟨w,A,ct⟩ := st.cell th
  obtain ⟨_,f,m,p⟩ := st.reaches th _ it z a₀
  obtain ⟨_,g,n,q⟩ := st.reaches th _ it c b₀
  obtain ⟨j,jt,ij,_,_,t,u,v,cj,l,r,s,h,k⟩ :=
    (st.row th ct).directed lim it (st.entry th ct m) (st.entry th ct n)
  have tj : Map_d D j θ t := ⟨jt,_,_,ct,l⟩
  obtain ⟨x,_,xz⟩ := st.mid th (f := u) ⟨ij,_,_,cj,r⟩ tj m h p
  obtain ⟨a,_,ac⟩ := st.mid th (f := v) ⟨ij,_,_,cj,s⟩ tj n k q
  exact ⟨j,ij,x,a,t,tj,xz,ac⟩

theoremₛ below (hp : Ancestors_d D θ z p) (hq : Ancestors_d D θ c q)
    (st : Stage Z D H) (th : M.mem θ H) (lim : M.IsLimitOrdinal θ)
    (zc : M.mem z c) : Below_d D p q := by
  obtain ⟨i,it⟩ := lim.2.1
  obtain ⟨_,l⟩ := hp.1.get it
  obtain ⟨_,m⟩ := hq.1.get it
  obtain ⟨_,_,_,_,r⟩ :=
    common st th lim it (st.pts th (hp.2 _ _ l)).2 (st.pts th (hq.2 _ _ m)).2
  exact (hp.ray hq st th zc r).below

end Ancestors_d

end InfinitaryCombinatorics.Jensen.MorassTwo
