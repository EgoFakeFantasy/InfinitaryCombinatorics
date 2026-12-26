import MorassTwoStepCut

/-! # Factoring across a vertical product

If the last map hits r, use the common suffix at the preimage.
Otherwise its pivot separates all earlier images from the new one.
The pivot itself and any later source level are distinct cases.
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


namespace Through
variable (v₀ : Through D a b c h f g)
include v₀

theoremₛ hit_suffix (st : Stage Z D N) (bn : M.mem b N) (cn : M.mem c N)
    (prev : CommonAt_d D a f) (xa : Le_d x a)
    (p : Skips_d h x r y) (hit : HitLevel_d b g r) : ∃ m, Suffix_d D h x r y m := by
  have ob := st.ord.mem bn
  have oc := st.ord.mem cn
  obtain ⟨z,zb,xz,zy⟩ := v₀.eq.level v₀.first v₀.last v₀.full xa p.1
  obtain ⟨l,lb,lr⟩ := hit
  have lz := v₀.last.reflect_lt Z ob oc (.inr lb) zb lr zy p.2.1
  have gap : Skips_d f x l z := by
    refine ⟨xz,lz,?_⟩
    intro u ux v uv
    have ua : Le_d u a := .inr (xa.below v₀.ord ux)
    have vb := v₀.first.le ua uv
    obtain ⟨_,_,vt,_⟩ := v₀.last.fn.level vb
    exact v₀.last.reflect_lt Z ob oc vb (.inr lb) vt lr
      (p.2.2 _ ux _ (v₀.eq.1 _ _ _ ua uv vt))
  obtain ⟨_,q⟩ := prev _ _ _ xa gap
  exact v₀.carry_suffix st bn xa xz zy lr q

theoremₛ missed_suffix (st : Stage Z D N) (bn : M.mem b N) (cn : M.mem c N)
    (prev : CommonAt_d D a f) (xa : Le_d x a) (p : Skips_d h x r y)
    (pivot : Pivot_d D b g l w d) (lr : Le_d l r) (rw : M.mem r w) :
    ∃ m, Suffix_d D h x r y m := by
  have ob := st.ord.mem bn
  have oc := st.ord.mem cn
  have gw := pivot.2.1
  have wn := (v₀.last.le pivot.1 gw).inside st.ord cn
  have yn := (v₀.full.le xa p.1).inside st.ord cn
  obtain ⟨t,q⟩ := (pivot.2.2.suffix v₀.last st ob pivot.1 wn).refine_to st wn lr rw
  obtain ⟨z,zb,xz,zy⟩ := v₀.eq.level v₀.first v₀.last v₀.full xa p.1
  rcases pivot.above v₀.last Z ob oc lr p.2.1 zb zy with rfl|lz
  · obtain rfl := v₀.last.level_eq zb gw zy
    exact ⟨_,v₀.pull_suffix xa xz q⟩
  have gap : Skips_d f x l z := by
    refine ⟨xz,lz,?_⟩
    intro u ux v uv
    have ua : Le_d u a := .inr (xa.below v₀.ord ux)
    have vb := v₀.first.le ua uv
    obtain ⟨_,_,vt,_⟩ := v₀.last.fn.level vb
    have tr := p.2.2 _ ux _ (v₀.eq.1 _ _ _ ua uv vt)
    exact v₀.last.reflect_lt Z ob oc vb pivot.1 vt gw
      ((st.ord.mem wn).transitive _ rw _ tr)
  obtain ⟨_,u⟩ := prev _ _ _ xa gap
  exact v₀.join_suffix st bn yn xa xz zy gw u q

theoremₛ step_suffix (st : Stage Z D N) (bn : M.mem b N) (cn : M.mem c N)
    (prev : CommonAt_d D a f) (last : StepCut_d D b c g) : CommonAt_d D a h := by
  intro x r y xa p
  rcases last r ((v₀.full.le xa p.1).below (st.ord.mem cn) p.2.1) with hit|⟨_,_,_,q,s,t⟩
  · exact v₀.hit_suffix st bn cn prev xa p hit
  exact v₀.missed_suffix st bn cn prev xa p q s t

end Through

end InfinitaryCombinatorics.Jensen.MorassTwo
