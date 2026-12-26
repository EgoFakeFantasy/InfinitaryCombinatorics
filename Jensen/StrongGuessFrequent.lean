import StrongGuessMeets

/-! # A fixed rank with unboundedly many stationary fibres

At cofinality κ first press a point of the club above any prescribed
bound, then its rank. One rank works for unboundedly many bounds.
Ranking the resulting unbounded set supplies κ different markers.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Marker_d / markerGuess_m (κ F x i z) in M using I :=
  ⟪Formula.satisfies_isCofinality_iff(κ,z) ∧ ∃ C τ r,
    rd_entry0_sat_l(z,C,F) ∧ Or_subset_rank_d(C,τ,r) ∧ rd_entry0_sat_l(x,i,r)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Frequent_d / frequentGuess_m (κ θ F i x) in M using I :=
  ⟪∀ D, Oc_club_d(θ,D) → ∃ z ∈ D, Marker_d(κ,F,x,i,z)⟫

theoremₛ frequent_above (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F)
    (reg : M.IsRegularCardinal (pairs Z) κ) (m : M.mem v θ) :
    ∃ i, M.mem i κ ∧ ∃ x, M.mem x θ ∧ M.mem v x ∧ Frequent_d (pairs Z) κ θ F i x := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪x, z ∈ θ | v ∈ x ∧ ∃ i ∈ κ, Marker_d(κ,F,x,i,z)⟫ using I
  have step (D) (d : Oc_club_d θ D) : ∃ z, M.mem z D ∧ ∃ x, M.mem x z ∧
      M.mem v x ∧ ∃ i, M.mem i κ ∧ Marker_d I κ F x i z := by
    obtain ⟨B,b,k⟩ := oc_tail_club_l (ZF.modelsKP Z) ctx.top.lim m
    obtain ⟨E,e,t⟩ := oc_inter_club_l I Z ctx.hw ctx.top.wk ctx.top.reg d b
    obtain ⟨z,n,cf⟩ := oc_club_cf_member_l I ctx.choice ctx.top.reg reg ctx.kt e
    obtain ⟨a,g⟩ := (t _).mp n
    have zt := d.1.1 _ a
    obtain ⟨C,f⟩ := rows.get z ((rows.limits z).mpr
      ((limit_iff rows.height zt).mpr (cf_lim (Z := Z) cf)))
    obtain ⟨x,xc,l⟩ := (rows.club f).2 _ ((k _).mp g).2
    obtain ⟨τ,r,sub,q⟩ := rows.rank f
    obtain ⟨i,h,w⟩ := q.2.1.1.1.2.2 x xc
    exact ⟨z,a,x,(rows.club f).1.1 _ xc,l,i,sub i h,cf,C,τ,r,f,q,w⟩
  obtain ⟨x,xt,s⟩ := ctx.press read step
  obtain ⟨_,_,vx,_⟩ := s θ (oc_self_club_l ctx.top.lim)
  obtainₛ G, _relG, j := ⟪i, z ∈ θ | i ∈ κ ∧ Marker_d(κ,F,x,i,z)⟫ using I
  obtain ⟨i,l,b⟩ := ctx.press_small j (fun D d =>
    (s D d).imp fun _ p => ⟨p.1,p.2.2⟩)
  exact ⟨i,l,x,xt,vx,b⟩

theoremₛ frequent_rank (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F)
    (reg : M.IsRegularCardinal (pairs Z) κ) :
    ∃ i W, M.mem i κ ∧ M.MemberSubset W θ ∧ Oc_acc_d W θ ∧
      ∀ x, M.mem x W → Frequent_d (pairs Z) κ θ F i x := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪i, v ∈ θ | i ∈ κ ∧
    ∃ x ∈ θ, v ∈ x ∧ Frequent_d(κ,θ,F,i,x)⟫ using I
  have step (D) (d : Oc_club_d θ D) : ∃ v, M.mem v D ∧ ∃ i, M.mem i κ ∧
      ∃ x, M.mem x θ ∧ M.mem v x ∧ Frequent_d I κ θ F i x := by
    obtain ⟨v,m,_⟩ := d.2 _ ctx.kt
    exact ⟨v,m,frequent_above ctx rows reg (d.1.1 _ m)⟩
  obtain ⟨i,k,s⟩ := ctx.press_small read step
  obtainₛ W, w := ⟪x ∈ θ | Frequent_d(κ,θ,F,i,x)⟫ using I
  have unb (u) (m : M.mem u θ) : ∃ x, M.mem x θ ∧ M.mem u x ∧ M.mem x W := by
    obtain ⟨B,b,t⟩ := oc_tail_club_l (ZF.modelsKP Z) ctx.top.lim m
    obtain ⟨v,a,x,l,g,p⟩ := s B b
    exact ⟨x,l,(ctx.ht.1.mem l).transitive _ g _ ((t _).mp a).2,(w x).mpr ⟨l,p⟩⟩
  exact ⟨i,W,k,fun _ n => ((w _).mp n).1,
    ⟨(unb _ ctx.kt).imp fun _ a => ⟨a.1,a.2.2⟩,unb⟩,fun _ n => ((w _).mp n).2⟩

theoremₛ Context.many (ctx : Context Z ω κ θ) (sub : M.MemberSubset W θ)
    (a : Oc_acc_d W θ) : M.CardinalLessOrEqual (pairs Z) κ W := by
  let I := pairs Z
  obtain ⟨_,r,q⟩ := or_subset_rank_l I Z ctx.ht.1 sub
  have b := cf_le_rank (Z := Z) ctx.top.reg sub a q
  obtainₛ (point) G, g, read := ⟪i ∈ κ ↦ x ∈ W | rd_entry0_sat_l(x,i,r)⟫ using I
  case value =>
    intro i m
    obtain ⟨x,k,e⟩ := q.2.1.2 i (b i (ctx.ht.1.transitive _ ctx.kt _ m))
    exact ⟨x,k,e,fun _ h => q.2.1.1.2 _ _ _ e h⟩
  exact ⟨G,g,fun i j x e f =>
    q.2.1.1.1.1.2 _ _ _ ((read i x).mp e).2 ((read j x).mp f).2⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
