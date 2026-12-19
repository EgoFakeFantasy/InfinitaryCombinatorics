import MorassCut

/-! # Sending a cut to a new last mark

Composing with the split fixes the whole strict initial segment.
For every old point, the preimages of its lower points also lie
strictly below the cut. Therefore gap bounds pass to the new graph.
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

theoremₛ AddsMark_d.old (add : AddsMark_d F y v H)
    (m : Rd_entry_d t b F) : Rd_entry_d t b H := (add _ _).mpr (.inl m)

theoremₛ RankBound_d.extend (b : RankBound_d F y c)
    (add : AddsMark_d F x v H) : RankBound_d H y c := by
  obtain ⟨t,ty,d,e,l⟩ := b
  exact ⟨t,ty,d,add.old e,l⟩

theoremₛ ReadsBelow_d.extend (r : ReadsBelow_d S F i k g x f)
    (add : AddsMark_d F y v H) : ReadsBelow_d S H i k g x f := by
  intro t tx z d tz td
  obtain ⟨b,a,c⟩ := r t tx z d tz td
  exact ⟨b,add.old a,c⟩

theoremₛ GapsBelow_d.extend (g : GapsBelow_d F y a f)
    (add : AddsMark_d F x v H) : GapsBelow_d H y a f :=
  fun _ l _ e _ m => (g _ l _ e _ m).imp id fun r => r.extend add

theoremₛ CutLift_d.split (c : CutLift_d D S F h i k g x y a d)
    (ctx : Stage Z D n) (jn : M.mem j n)
    (m : Map_d D h j r) (fix : Fixed_d d r) (dv : Rd_entry_d d v r)
    (add : AddsMark_d F y v H)
    (lt : ∀ t, M.mem t x → ∀ u, Located_d S i t k u → M.mem u a) :
    CutLift_d D S H j i k g x y a v := by
  obtain ⟨f,mf,ad,read,gaps⟩ := c
  have hn := ctx.down jn m.1
  obtain ⟨p,mp,t⟩ := ctx.compose jn mf m
  have low {u b} (ub : Rd_entry_d u b f) (ua : M.mem u a) :
      Rd_entry_d u b p :=
    t _ _ _ ub (fix _ ((ctx.strict hn mf ub ad).mp ua))
  refine ⟨p,mp,t _ _ _ ad dv,?_,?_⟩
  · intro z zx s u zs zu
    obtain ⟨b,e,ub⟩ := read _ zx _ _ zs zu
    exact ⟨b,add.old e,low ub (lt _ zx _ zu)⟩
  intro u ua b ub w wb
  obtain ⟨b',e,_⟩ := ctx.mid jn mf m mp t ub
  obtain rfl := ctx.value jn mp ub (low e ua)
  rcases gaps _ ua _ e _ wb with ⟨s,sw⟩|a'
  · obtain ⟨_,_,c₀,du⟩ := (ctx.bounds hn mf ad).2
    have wd := ((ctx.row hn c₀).1.mem du).transitive _ ((ctx.strict hn mf e ad).mp ua) _ wb
    exact .inl ⟨s,low sw ((ctx.strict hn mf sw ad).mpr wd)⟩
  exact .inr (a'.extend add)

end InfinitaryCombinatorics.Jensen.Morass
