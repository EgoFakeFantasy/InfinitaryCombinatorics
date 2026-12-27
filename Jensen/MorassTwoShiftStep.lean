import MorassTwoShiftLaw

/-! # The level graph of a right branch

An amalgamation right branch has a single jump at its pivot.
Precomposing with a lower inclusion preserves this description
whenever the pivot is a proper level in the smaller source.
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

theoremₛ Shift.single (s₀ : Shift M x a b f) (Z : M.Models ZF)
    (xa : Rd_entry_d x a f) : SingleGap_d f x a := by
  refine ⟨s₀.fix,xa,?_⟩
  rintro i ⟨y,iy,t,ty,bound⟩
  have ir := KP.mem_irrefl_d (ZF.modelsKP Z)
  rcases s₀.oa.compare_eq_l Z.1 (s₀.arr.fn.bound_l iy).1 s₀.ca with e|l|l
  · exact e
  · obtain rfl := s₀.arr.eq iy (s₀.fix _ l)
    exact (ir _ (bound _ ty _ (s₀.fix _ ((s₀.oa.mem s₀.ca).transitive _ l _ ty)))).elim
  have at' := bound _ l _ xa
  have tb := s₀.ob.transitive _ (s₀.arr.fn.bound_l iy).2 _ ty
  obtain ⟨_,qt⟩ := s₀.onto _ tb (fun ta => ir _ (s₀.oa.transitive _ ta _ at'))
  exact (ir _ (bound _ ((s₀.arr.strict qt iy).mpr ty) _ qt)).elim

theoremₛ SingleGap_d.after_fixed (s₀ : SingleGap_d g x y) (Z : M.Models ZF)
    (af : Arrow_d a b f) (ag : Arrow_d b c g) (ah : Arrow_d a c h)
    (oa : M.IsOrdinal a) (oc : M.IsOrdinal c) (xa : M.mem x a)
    (fix : Fixed_d a f) (mul : Product_d f g h) : SingleGap_d h x y := by
  refine ⟨fun _ l => mul _ _ _ (fix _ (oa.transitive _ xa _ l)) (s₀.1 _ l),
    mul _ _ _ (fix _ xa) s₀.2.1,?_⟩
  intro i gap
  obtain ⟨_,v,_⟩ := id gap
  rcases gap.factors Z af ag ah oc mul (fix _ (ah.fn.bound_l v).1) with a'|b'
  · exact (a'.not_fixed Z af oa fix).elim
  exact s₀.2.2 _ b'

theoremₛ UpperDiagram.right_restrict (ctx : UpperDiagram Z D N U H)
    (lh : M.mem l H) (jk : M.mem j k) (cj : Cell_d U j a A)
    (ck : Cell_d U k b B) (cl : Cell_d U l c C) (n₀ : Leg_d U k l n)
    (rt : Right_d D b c x n) (xa : M.mem x a) :
    ∃ r t, Leg_d U j l r ∧ LevelMap_d a c r t ∧ SingleGap_d t x b ∧
      ∀ z y, M.mem z a → Rd_entry_d z y t → Level_d n z y := by
  have kh := ctx.ord.transitive _ lh _ n₀.1
  have jh := ctx.ord.transitive _ kh _ jk
  have row := ctx.stages.row lh cl
  have oa := ctx.stages.ord jh cj
  have ob := ctx.stages.ord kh ck
  have oc := ctx.stages.ord lh cl
  have left := ctx.spans _ kh _ jk _ _ _ _ cj ck
  obtain ⟨_,d⟩ := Initial.some_map ctx.low (ctx.bound _ kh _ _ ck) left.1
  obtain ⟨_,p,_,fix,_⟩ := left.2 _ d
  obtain ⟨r,q,mul⟩ := (row.triple jk n₀.1 cj).1 _ _ p n₀
  have ep := (ctx.stages.row kh ck).map cj p
  have en := row.map ck n₀
  have eq := row.map cj q
  obtain ⟨_,u⟩ := ep.level_map Z oa ob
  obtain ⟨_,v⟩ := en.level_map Z ob oc
  obtain ⟨t,w⟩ := eq.level_map Z oa oc
  have s₀ := (rt.shift Z ob oc en v).single Z (v.entry en rt.1 rt.2.2.1.1)
  refine ⟨r,t,q,w,s₀.after_fixed Z u.arrow v.arrow w.arrow oa oc xa
    (fun _ l => u.entry ep l (fix.1 _ l)) (u.product v w eq mul),?_⟩
  intro z y za e
  have zb := ob.transitive _ left.1 _ za
  obtain ⟨_,_,p₀,_⟩ := en.fn.level (.inr zb)
  exact eq.level_eq (.inr za) (mul.1 _ _ _ (.inr za) (fix.1 _ za) p₀) (w.level e) ▸ p₀

theoremₛ UpperDiagram.right_shift (ctx : UpperDiagram Z D N U H)
    (lh : M.mem l H) (jk : M.mem j k) (cj : Cell_d U j a A)
    (ck : Cell_d U k b B) (cl : Cell_d U l c C) (n₀ : Leg_d U k l n)
    (rt : Right_d D b c x n) (xa : M.mem x a) : ShiftLeg_d U j l x b := by
  obtain ⟨_,_,leg,view,gap,_⟩ := ctx.right_restrict lh jk cj ck cl n₀ rt xa
  exact ⟨_,_,_,_,_,_,cj,cl,leg,view,gap⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
