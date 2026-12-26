import MorassTwoTraces

/-! # Comparison of the three ordinal coordinates

A level image which contains every ordinal below i has rank at
least i. The same argument compares widths through a lower arrow
and point images through one fixed arrow of a second diagram.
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

/-- The model's set of regressive inputs supplies the induction.
No evaluation of an external function on its ordinals is needed. -/
private theoremₛ compare_traces (Z : M.Models ZF) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    {P : M.Domain → M.Domain → Prop}
    (read : ∀ x, M.mem x F ↔ M.mem x a ∧ ∃ y, M.mem y x ∧ M.mem y b ∧ P x y)
    (total : ∀ x, M.mem x a → ∃ y, M.mem y b ∧ P x y)
    (inc : ∀ x t y r, M.mem x t → M.mem t a → M.mem y b → M.mem r b →
      P x y → P t r → M.mem y r) : Le_d a b := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa ob with e|lt|lt
  · exact .inl e
  · exact .inr lt
  obtain ⟨y,yb,p⟩ := total b lt
  obtain ⟨t,h,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨b,(read b).mpr ⟨lt,y,yb,yb,p⟩⟩
  obtain ⟨ta,r,rt,rb,q⟩ := (read t).mp h
  have ra := oa.transitive _ ta _ rt
  obtain ⟨z,zb,hz⟩ := total r ra
  exact (min r ((read r).mpr ⟨ra,z,inc _ _ _ _ rt ta zb rb hz q,zb,hz⟩) rt).elim

theoremₛ Embedding_d.level_rank (p : Embedding_d D a b f) (Z : M.Models ZF)
    (oi : M.IsOrdinal i) (oa : M.IsOrdinal a) (xa : M.mem x a)
    (hits : ∀ t, M.mem t i → ∃ r, M.mem r x ∧ Level_d f r t) :
    Le_d i x := by
  obtainₛ F, read := ⟪t ∈ i | ∃ r ∈ t, r ∈ x ∧ Level_d(f,r,t)⟫
  refine compare_traces Z oi (oa.mem xa) (P := fun t r => Level_d f r t) read hits ?_
  intro l t u r lt ti ux rx ul rt
  have ua := oa.transitive _ xa _ ux
  have ra := oa.transitive _ xa _ rx
  rcases oa.compare_eq_l Z.1 ua ra with rfl|ur|ru
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) t (p.level_eq (.inr ra) ul rt ▸ lt)).elim
  · exact ur
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((oi.mem ti).transitive
    _ lt _ (p.2.1.2.1 _ _ _ _ ru (.inr ua) rt ul))).elim

theoremₛ lower_width_le (st : Stage Z D H) (xH : M.mem x H)
    (ci : Cell_d D i u A) (cx : Cell_d D x w B) (ix : Le_d i x) :
    Le_d u w := by
  rcases ix with rfl|ix
  · exact .inl (st.diag.1.eq xH ci cx).1
  obtain ⟨p,pw⟩ := (st.row xH cx).2.1
  obtain ⟨_,f,m,_⟩ := st.reaches xH i ix p ⟨w,B,cx,pw⟩
  have arrow := st.arrow xH ci cx m
  obtainₛ F, read := ⟪t ∈ u | ∃ r ∈ t, r ∈ w ∧ rd_entry0_sat_l(t,r,f)⟫
  refine compare_traces Z (st.row (st.down xH ix) ci).1 (st.row xH cx).1
    (P := fun t r => Rd_entry_d t r f) read ?_ ?_
  · intro t tu
    obtain ⟨r,e⟩ := arrow.get tu
    exact ⟨r,(arrow.fn.bound_l e).2,e⟩
  exact fun _ _ _ _ lt _ _ _ e h => (arrow.strict e h).mp lt

set_predicate PullBackPoint_d / morassTwoPullBackPoint_m (f x g u r) in M :=
  ⟪∃ v, Point_d(f,x,u,v) ∧ rd_entry0_sat_l(r,v,g)⟫

theoremₛ Embedding_d.point_rank (p : Embedding_d D a b f) (xa : M.mem x a)
    (dx : Cell_d D x w B) (ow : M.IsOrdinal w) (st : Stage Z V H) (kh : M.mem k H)
    (m : Map_d V i k g) (sα : Rd_entry_d s α g)
    (hits : ∀ u, M.mem u w → ∃ r, M.mem r s ∧ PullBackPoint_d f x g u r) :
    Le_d w s := by
  obtain ⟨d,A,c,sd⟩ := (st.bounds kh m sα).1
  have os := (st.row (st.down kh m.1) c).1.mem sd
  obtainₛ F, read := ⟪t ∈ w | ∃ r ∈ t, r ∈ s ∧ PullBackPoint_d(f,x,g,t,r)⟫
  refine compare_traces Z ow os (P := PullBackPoint_d f x g) read hits ?_
  rintro u t l r ut tw _ _ ⟨_,pu,gl⟩ ⟨_,pt,gr⟩
  exact (st.strict kh m gl gr).mpr (p.2.1.2.2.1 _ _ _ _ _ (.inr xa)
    ⟨_,_,dx,ow.transitive _ tw _ ut⟩ ⟨_,_,dx,tw⟩ ut pu pt)

end InfinitaryCombinatorics.Jensen.MorassTwo
