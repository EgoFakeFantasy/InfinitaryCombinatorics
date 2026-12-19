import MorassSplitRow

/-! # Intervals in a projected comparison

An arrow that fills the interval from a lower anchor to an upper
coordinate agrees there with any straight arrow through the anchor.
Filled intervals descend through factorizations.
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

set_predicate Filled_d / filledInterval_m (f a b) in M :=
  ⟪∀ u v w, rd_entry0_sat_l(a,u,f) → rd_entry0_sat_l(b,v,f) → u ∈ w → w ∈ v →
    ∃ t, rd_entry0_sat_l(t,w,f)⟫

theoremₛ Straight_d.fills (s : Straight_d f u) (ctx : Stage Z D h)
    (jh : M.mem j h) (m : Map_d D i j f) (au : Rd_entry_d a u f) (b : M.Domain) :
    Filled_d f a b := by
  intro x y w ax by' xw wy
  obtain rfl := ctx.value jh m au ax
  exact s _ _ _ by' xw wy

theoremₛ Filled_d.value (p : Filled_d f a b)
    (ctx : Stage Z D h) (jh : M.mem j h) (m : Map_d D i j f) (n : Map_d D i j g)
    (au : Rd_entry_d a u f) (au' : Rd_entry_d a u g)
    (bv : Rd_entry_d b v f) (bw : Rd_entry_d b w g)
    (s : Straight_d g u) (ab : M.mem a b) : v = w := by
  obtain ⟨_,_,c,v₀⟩ := (ctx.bounds jh m bv).2
  rcases (ctx.row jh c).1.compare_eq_l Z.1 v₀ (ctx.point jh c (ctx.bounds jh n bw).2)
      with eq|vw|wv
  · exact eq
  · exact (s.no_over ctx jh m n bv bw ((ctx.strict jh m au bv).mp ab) vw).elim
  obtain ⟨t,tw⟩ := p _ _ _ au bv ((ctx.strict jh n au' bw).mp ab) wv
  obtain rfl := ctx.uniq jh ⟨_,m,tw⟩ ⟨_,n,bw⟩
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (ctx.value jh m bv tw ▸ wv)).elim

theoremₛ Filled_d.concat (p : Filled_d f a b) (q : Filled_d f b c)
    (ctx : Stage Z D h) (jh : M.mem j h) (m : Map_d D i j f) (pt : Pt_d D i b) :
    Filled_d f a c := by
  intro u w t au cw ut tw
  obtain ⟨v,bv⟩ := ctx.get jh m pt
  obtain ⟨_,_,d,wt⟩ := (ctx.bounds jh m cw).2
  have o := (ctx.row jh d).1
  rcases o.compare_eq_l Z.1 (o.transitive _ wt _ tw)
      (ctx.point jh d (ctx.bounds jh m bv).2) with rfl|tv|vt
  · exact ⟨_,bv⟩
  · exact p _ _ _ au bv ut tv
  exact q _ _ _ bv cw vt tw

theoremₛ Straight_d.raise (s : Straight_d f u)
    (ctx : Stage Z D h) (jh : M.mem j h) (m : Map_d D i j f)
    (au : Rd_entry_d a u f) (bv : Rd_entry_d b v f) (ab : M.mem a b) :
    Straight_d f v := by
  intro t w c tw vc cw
  obtain ⟨_,_,d,ww⟩ := (ctx.bounds jh m tw).2
  have o := (ctx.row jh d).1
  exact s _ _ _ tw ((o.mem (o.transitive _ ww _ cw)).transitive
    _ vc _ ((ctx.strict jh m au bv).mp ab)) cw

theoremₛ Straight_d.factor (s : Straight_d p v)
    (ctx : Stage Z D h) (lh : M.mem l h) (m : Map_d D k j f) (n : Map_d D j l g)
    (r : Map_d D k l p) (c : Product_d f g p)
    (au : Rd_entry_d a u f) (av : Rd_entry_d a v p) : Straight_d f u := by
  have jh := ctx.down lh n.1
  obtain ⟨v',uv⟩ := ctx.get lh n (ctx.bounds jh m au).2
  obtain rfl := ctx.value lh r av (c _ _ _ au uv)
  intro t w z tw uz zw
  obtain ⟨b,wb⟩ := ctx.get lh n (ctx.bounds jh m tw).2
  obtain ⟨d,zd⟩ := ctx.get lh n (under_point ctx jh (ctx.bounds jh m tw).2 zw)
  obtain ⟨x,xd⟩ := s _ _ _ (c _ _ _ tw wb) ((ctx.strict lh n uv zd).mp uz)
    ((ctx.strict lh n zd wb).mp zw)
  obtain ⟨y,xy,yd⟩ := ctx.mid lh m n r c xd
  obtain rfl := ctx.uniq lh ⟨_,n,yd⟩ ⟨_,n,zd⟩
  exact ⟨x,xy⟩

end InfinitaryCombinatorics.Jensen.Morass
