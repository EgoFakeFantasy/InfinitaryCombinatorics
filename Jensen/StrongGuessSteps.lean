import StrongGuessStatement

/-! # Consecutive points in an internal row

All minimizations below are on separated sets in the model.
The predecessor lemma uses closure of the row at a nonzero
supremum. No external well-foundedness is needed.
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


theoremₛ Step_d.unique (Z : M.Models ZF) (zo : M.IsOrdinal z) (sub : M.MemberSubset C z)
    (s : Step_d C x y) (t : Step_d C x w) : y = w := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (zo.mem (sub _ s.2.1)) (zo.mem (sub _ t.2.1))
    with e|l|l
  · exact e
  · exact (t.2.2.2 _ s.2.1 s.2.2.1 l).elim
  exact (s.2.2.2 _ t.2.1 t.2.2.1 l).elim

theoremₛ Step_d.cut (s : Step_d C x y) (ao : M.IsOrdinal a)
    (t : Trace C a B) (l : M.mem y a) : Step_d B x y :=
  ⟨(t _).mpr ⟨s.1,ao.transitive _ l _ s.2.2.1⟩,(t _).mpr ⟨s.2.1,l⟩,
    s.2.2.1,fun u h => s.2.2.2 u ((t _).mp h).1⟩

theoremₛ Step_d.of_cut (s : Step_d B x y) (ao : M.IsOrdinal a) (t : Trace C a B) :
    Step_d C x y :=
  ⟨((t _).mp s.1).1,((t _).mp s.2.1).1,s.2.2.1,fun u h l k =>
    s.2.2.2 u ((t _).mpr ⟨h,ao.transitive _ ((t _).mp s.2.1).2 _ k⟩) l k⟩

theoremₛ Step_d.isolated (s : Step_d C x y) : ¬ Oc_acc_d C y := by
  intro h
  obtain ⟨v,l,k,m⟩ := h.2 _ s.2.2.1
  exact s.2.2.2 _ m k l

theoremₛ next_step (Z : M.Models ZF) (c : ClubIn C z) (m : M.mem x C) :
    ∃ y, Step_d C x y := by
  obtainₛ B, read := ⟪u ∈ C | x ∈ u⟫
  obtain ⟨w,_,n,l⟩ := c.2.1 _ (c.1 _ m)
  obtain ⟨y,h,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨w,(read w).mpr ⟨n,l⟩⟩
  have p := (read y).mp h
  exact ⟨y,m,p.1,p.2,fun t tc xt => least _ ((read _).mpr ⟨tc,xt⟩)⟩

theoremₛ previous_step (Z : M.Models ZF) (zo : M.IsOrdinal z) (c : ClubIn C z)
    (m : M.mem y C) (left : ∃ v, M.mem v C ∧ M.mem v y) (no : ¬ Oc_acc_d C y) :
    ∃ x, Step_d C x y := by
  obtain ⟨v,vc,vy⟩ := left
  have yo := zo.mem (c.1 _ m)
  have fail : ¬ ∀ u, M.mem u y → ∃ t, M.mem t y ∧ M.mem u t ∧ M.mem t C :=
    fun h => no ⟨⟨v,vy,vc⟩,h⟩
  have ex : ∃ b, M.mem b y ∧ ¬ ∃ t, M.mem t y ∧ M.mem b t ∧ M.mem t C :=
    Classical.byContradiction fun n => fail (fun b by' =>
      Classical.byContradiction fun bad => n ⟨b,by',bad⟩)
  obtain ⟨b,by',bad⟩ := ex
  obtainₛ B, read := ⟪u ∈ y | ∀ t ∈ C, t ∈ y → ¬ u ∈ t⟫
  have bB := (read b).mpr ⟨by',fun t tc ty bt => bad ⟨t,ty,bt,tc⟩⟩
  obtain ⟨x,h,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨b,bB⟩
  obtain ⟨xy,max⟩ := (read x).mp h
  have xc : M.mem x C := by
    apply Classical.byContradiction
    intro off
    have strict (u) (uc : M.mem u C) (uy : M.mem u y) : M.mem u x := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (yo.mem uy) (yo.mem xy) with e|l|l
      · exact (off (e ▸ uc)).elim
      · exact l
      exact (max _ uc uy l).elim
    refine off (c.2.2 x (zo.transitive _ (c.1 _ m) _ xy) ⟨v,strict v vc vy⟩ ?_)
    intro u ux
    have ne : ¬ ∀ t, M.mem t C → M.mem t y → ¬ M.mem u t :=
      fun p => least u ((read u).mpr ⟨yo.transitive _ xy _ ux,p⟩) ux
    apply Classical.byContradiction
    intro missing
    exact ne (fun t tc ty ut => missing ⟨t,strict t tc ty,tc,ut⟩)
  exact ⟨x,xc,m,xy,fun t tc xt ty => max t tc ty xt⟩

theoremₛ rank_acc (Z : M.Models ZF) (zo : M.IsOrdinal z) (c : ClubIn C z)
    (rank : Or_subset_rank_d (pairs Z) C τ r) (e : Rd_entry_d y i r)
    (lim : M.IsLimitOrdinal i) : Oc_acc_d C y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨j,ji⟩ := lim.2.1
  obtain ⟨v,vc,vy,_⟩ := (rank.2.2 _ _ e _).mp ji
  have f := rank.2.1.1.1
  obtain ⟨x,s⟩ := previous_step Z zo c (f.input_mem_of_pairMember e) ⟨v,vc,vy⟩ no
  obtain ⟨a,_,xa⟩ := f.2.2 _ s.1
  obtain ⟨b,bi,ab⟩ := lim.2.2 _ ((rank_lt_iff Z rank e xa).mp s.2.2.1)
  obtain ⟨w,wc,wy,wb⟩ := (rank.2.2 _ _ e _).mp bi
  exact s.2.2.2 _ wc ((rank_lt_iff Z rank wb xa).mpr ab) wy

end InfinitaryCombinatorics.Jensen.StrongGuessing
