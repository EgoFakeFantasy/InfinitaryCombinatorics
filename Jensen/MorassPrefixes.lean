import MorassRays

/-! # Every point below a path coordinate gives a unique lower path

Following the images of a fixed smaller point through all later
arrows is a cofinal prescription. Agreement below a common image
makes the prescription independent of the arrows used.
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

set_predicate TracePt_d / tracePt_m (D q i x a j y) in M :=
  ⟪∃ b, rd_entry0_sat_l(j,b,q) ∧ Rect_d(D,i,x,a,j,y,b)⟫

theoremₛ under_point (ctx : Stage Z D h) (ih : M.mem i h)
    (p : Pt_d D i a) (m : M.mem x a) : Pt_d D i x := by
  obtain ⟨u,B,c,t⟩ := p
  exact ⟨u,B,c,(ctx.row ih c).1.transitive _ t _ m⟩

theoremₛ Path_d.trace (p₀ : Path_d D h q) (ctx : Stage Z D h)
    (ia : Rd_entry_d i a q) (xa : M.mem x a) (jh : M.mem j h) (ij : M.mem i j) :
    ∃ y, TracePt_d D q i x a j y := by
  obtain ⟨b,jb⟩ := p₀.get jh
  obtain ⟨f,m,u⟩ := p₀.edge ij ia jb
  obtain ⟨y,g⟩ := ctx.get jh m (under_point ctx (p₀.idx ia) (p₀.point ia) xa)
  exact ⟨y,b,jb,f,m,g,u⟩

theoremₛ TracePt_d.bound (e : TracePt_d D q i x a j y)
    (ctx : Stage Z D h) (p₀ : Path_d D h q) : M.mem j h ∧ Pt_d D j y := by
  obtain ⟨b,jb,r⟩ := e
  exact ⟨p₀.idx jb,(ctx.pts (p₀.idx jb) r.left).2⟩

theoremₛ TracePt_d.rise (e : TracePt_d D q i x a j y) (f : TracePt_d D q i x a k z)
    (ctx : Stage Z D h) (p₀ : Path_d D h q) (xa : M.mem x a) (jk : M.mem j k) :
    Edge_d D j y k z := by
  obtain ⟨b,jb,r⟩ := e
  obtain ⟨c,kc,s⟩ := f
  have kh := p₀.idx kc
  have jh := p₀.idx jb
  obtain ⟨u,v,t,l⟩ := ctx.rect_chain kh r.left.lt jk s
  obtain rfl := ctx.uniq kh l.right (p₀.edge jk jb kc)
  obtain ⟨_,m,xu,av⟩ := t
  have xy := ctx.match_at jh r xa m av
  exact ctx.value jh m xu xy ▸ l.left

theoremₛ Path_d.prefix (p₀ : Path_d D h q) (ctx : Stage Z D h)
    (lim : M.IsLimitOrdinal h) (ia : Rd_entry_d i a q) (xa : M.mem x a) :
    ∃ p, Path_d D h p ∧ Ray_d D p q i x a := by
  let I := pairs Z
  obtain ⟨W,bound⟩ := path_bound Z D
  obtainₛ U, add := ⟪h ∪ W⟫
  obtainₛ A, _rel, read := ⟪j, y ∈ U | TracePt_d(D,q,i,x,a,j,y)⟫ using I
  have iff' j y : Rd_entry_d j y A ↔ TracePt_d D q i x a j y := by
    refine (read j y).trans ⟨fun r => r.2.2,fun r => ?_⟩
    obtain ⟨jh,m⟩ := r.bound ctx p₀
    exact ⟨(add j).mpr (.inl jh),(add y).mpr (.inr (bound _ _ m)),r⟩
  have guide : Guide Z D h A := by
    refine ⟨ctx,fun {_ _} m => ((iff' _ _).mp m).bound ctx p₀,?_,?_⟩
    · intro j jh
      obtain ⟨k,kh,ik,jk⟩ := higher Z lim (p₀.idx ia) jh
      obtain ⟨y,m⟩ := p₀.trace ctx ia xa kh ik
      exact ⟨k,jk,y,(iff' _ _).mpr m⟩
    intro j y k z jk jy kz
    exact ((iff' _ _).mp jy).rise ((iff' _ _).mp kz) ctx p₀ xa jk
  obtain ⟨p,hp,r⟩ := guide.path
  have rect {j b} (ij : M.mem i j) (jb : Rd_entry_d j b q) :
      ∃ y, Rd_entry_d j y p ∧ Rect_d D i x a j y b := by
    obtain ⟨y,m⟩ := p₀.trace ctx ia xa (p₀.idx jb) ij
    have jy := r _ _ ((iff' _ _).mpr m)
    obtain ⟨b',jb',c⟩ := m
    exact ⟨y,jy,p₀.eq jb' jb ▸ c⟩
  obtain ⟨j,jh,ij⟩ := lim.2.2 _ (p₀.idx ia)
  obtain ⟨b,jb⟩ := p₀.get jh
  obtain ⟨y,jy,c⟩ := rect ij jb
  obtain ⟨x',ix⟩ := hp.get (p₀.idx ia)
  refine ⟨p,hp,ctx.uniq jh (hp.edge ij ix jy) c.left ▸ ix,ia,xa,?_⟩
  intro k z l ik kz kl
  obtain ⟨z',kz',a'⟩ := rect ik kl
  exact hp.eq kz' kz ▸ a'

end InfinitaryCombinatorics.Jensen.Morass
