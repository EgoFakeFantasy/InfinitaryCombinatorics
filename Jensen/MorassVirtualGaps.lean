import MorassVirtualPath

/-! # Pulling back the interval below a projected endpoint

Any hole all the way up to the new endpoint lies below an older
mark. A path above the older marks can therefore be pulled back
already at the last source, even when there is no greatest anchor.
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

namespace Fan
variable (fan : Fan Z G D h S y Q i k g x a)
include fan

theoremₛ project_straight (m : Projection_d G D h S i k g x s f)
    (tx : M.mem t x) (b : AnchorAt_d G D h S i k g s t z d r v)
    (no : NoHit_d G i h z s) : Straight_d f v := by
  have hd := b.2.2.1.2 _ _ ⟨i,fan.ih,t,⟨g,fan.recd,b.1⟩,b.2.1⟩
  have sh := b.2.2.1.1.idx b.2.2.2
  obtain ⟨e,r₀,dv,st⟩ := fan.straight _ sh _ _ _ (b.2.2.1.1.edge m.1.1 hd b.2.2.2)
  have e₀ : Projection_d G D h S i k g x s e :=
    ⟨r₀,t,tx,z,d,r,v,b,no,dv,st⟩
  exact fan.unique_projection e₀ m ▸ st

theoremₛ cover (vp : VirtualPath_d G D h S i k g x a p)
    (m : Projection_d G D h S i k g x s f) (sv : Rd_entry_d s v p)
    (uv : M.mem u v) : (∃ t, Rd_entry_d t u f) ∨ Covered_d D Q p s u := by
  have av := fan.virtual_image vp m sv
  obtain ⟨mf,t,tx,z,d,r,w,b,_,dw,st⟩ := m
  have sh := vp.1.idx sv
  have ray := fan.virtual_ray vp tx b.1 b.2.1 b.2.2.1
  have rw := ray.later fan.toStage b.2.2.1.1 vp.1 mf.1 b.2.2.2 sv
  have mr := (fan.threads r).mpr ⟨z,fan.zy tx b.1,b.2.2.1⟩
  obtain ⟨_,_,c,ve⟩ := (fan.bounds sh mf av).2
  have o := (fan.row sh c).1
  rcases o.compare_eq_l Z.1 (o.transitive _ ve _ uv)
      (o.transitive _ ve _ rw.lt) with rfl|uw|wu
  · exact .inl ⟨_,dw⟩
  · exact .inr ⟨r,mr,_,_,rw,.inr uw⟩
  exact .inl (st _ _ _ av wu uv)

theoremₛ virtual_pull (vp : VirtualPath_d G D h S i k g x a p)
    (lim : M.IsLimitOrdinal h) (hr : Path_d D h r) (rp : Below_d D r p)
    (fresh : ∀ t, M.mem t Q → ¬ UnderPath_d D r t) :
    ∃ b, Ray_d D r p k b a := by
  have ctx : Limit Z D h := ⟨fan.toStage,lim⟩
  obtain ⟨j,_,_,e⟩ := rp
  obtain ⟨s,sh,ks,js⟩ := higher Z lim fan.kh (hr.idx e.1)
  obtain ⟨u,su⟩ := hr.get sh
  obtain ⟨v,sv⟩ := vp.1.get sh
  have e' := e.later fan.toStage hr vp.1 js su sv
  obtain ⟨f,m⟩ := fan.project sh ks
  rcases fan.cover vp m sv e'.lt with ⟨b,bu⟩|c
  · exact ⟨b,ctx.pull_ray hr vp.1 e' vp.2.1 m.1 (fan.virtual_image vp m sv) bu⟩
  obtain ⟨t,mt,_,rt⟩ := c.earlier ctx fan.chain hr vp.1 e'.shadow
  exact (fresh _ mt rt).elim

theoremₛ virtual_recurrent (vp : VirtualPath_d G D h S i k g x a p)
    (lim : M.IsLimitOrdinal h) (kj : M.mem k j) (jb : Rd_entry_d j b p) :
    Recurrent_d D h Q p j b := by
  refine ⟨jb,?_⟩
  intro l lh
  have jh := vp.1.idx jb
  obtain ⟨s,sh,js,ls⟩ := higher Z lim jh lh
  obtain ⟨f,m⟩ := fan.project jh kj
  obtain ⟨e,r₀⟩ := fan.project sh (fan.earlier sh js kj)
  obtain ⟨n,mn,c⟩ := fan.factor_projection m r₀ js
  obtain ⟨v,sv⟩ := vp.1.get sh
  obtain ⟨b',ab',bv⟩ := fan.mid sh m.1 mn r₀.1 c (fan.virtual_image vp r₀ sv)
  obtain rfl := fan.value jh m.1 ab' (fan.virtual_image vp m jb)
  refine ⟨s,sh,ls,v,n,sv,mn,bv,?_⟩
  intro t tb z tz u uz
  have zv := (fan.strict sh mn tz bv).mp tb
  obtain ⟨_,_,d,ve⟩ := (fan.bounds sh mn bv).2
  rcases fan.cover vp r₀ sv (((fan.row sh d).1.mem ve).transitive _ zv _ uz) with ⟨w,wu⟩|q
  · obtain ⟨w',_,ww⟩ := fan.mid sh m.1 mn r₀.1 c wu
    exact .inl ⟨w',ww⟩
  exact .inr q

end Fan

end InfinitaryCombinatorics.Jensen.Morass
