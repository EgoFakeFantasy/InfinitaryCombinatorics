import MorassBounds

/-! # Exact widths at small and terminal limits

A small cofinal family controls an intermediate width. At height κ
a family that does not inject into κ already has order type κ⁺, since
the proper initial segments all inject into κ.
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

theoremₛ Numbered.segment (ctx : Numbered Z D h P T w)
    (base : Base Z ω κ) (hk : M.mem h κ)
    (width : ∀ i, M.mem i h → ∀ u B, Cell_d D i u B → M.mem u κ)
    (xw : M.mem x w) : M.mem x κ := by
  let I := pairs Z
  obtain ⟨q,mq,qx⟩ := ctx.preimage xw
  obtainₛ A, read := ⟪p ∈ P | Below_d(D,p,q)⟫
  have small := ctx.toLine.segment base hk width mq (A := A) fun p pa =>
    ((read p).mp pa).imp id Or.inr
  obtainₛ F, fn, entry := ⟪y ∈ x ↦ p ∈ A | rd_entry0_sat_l(p,y,T)⟫ using I
  case total =>
    intro y yx
    obtain ⟨p,_,py⟩ := ctx.preimage (ctx.wo.transitive _ xw _ yx)
    exact ⟨p,py⟩
  case unique => exact fun _ _ _ _ a b => ctx.inj a b
  case bound =>
    intro y p yx py
    exact (read p).mpr ⟨ctx.member py,(ctx.order py qx).mpr yx⟩
  apply Few_d.below _ base.reg.isCardinal (ctx.wo.mem xw)
  apply small.subsize
  exact ⟨F,fn,fun _ _ _ e f => ctx.eq ((entry _ _).mp e).2 ((entry _ _).mp f).2⟩

theoremₛ Numbered.small_width (ctx : Numbered Z D h P T w)
    (base : Base Z ω κ) (hk : M.mem h κ)
    (width : ∀ i, M.mem i h → ∀ u B, Cell_d D i u B → M.mem u κ)
    (size : Few_d (pairs Z) κ Q) (sub : M.MemberSubset Q P)
    (cof : ∀ p, M.mem p P → ∃ q, M.mem q Q ∧ UnderPath_d D p q) :
    M.mem w κ := by
  obtain ⟨_,r⟩ := (show M.Equinumerous (pairs Z) P w from ⟨T,ctx.bij⟩).symm Z (pairs Z)
  exact ((ctx.small base hk width size sub cof).subsize ⟨_,r.1⟩).below base.reg.isCardinal ctx.wo

theoremₛ Numbered.terminal (ctx : Numbered Z D κ P T w)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (width : ∀ i, M.mem i κ → ∀ u B, Cell_d D i u B → M.mem u κ)
    (big : ¬ M.CardinalLessOrEqual (pairs Z) P κ) : w = θ := by
  obtain ⟨kθ,b⟩ := base.next ht
  have upper : M.MemberSubset w θ :=
    fun _ xw => ctx.segment b kθ (fun i ik u B c =>
      b.ord.transitive _ kθ _ (width i ik u B c)) xw
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ctx.wo ht.1 with eq|wt|tw
  · exact eq
  · exact (big (smaller Z ⟨T,ctx.bij.1⟩ ((ht.2 _ ctx.wo).mp wt))).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (upper _ tw)).elim

end InfinitaryCombinatorics.Jensen.Morass
