import MorassCrossingEndpoints

/-! # A uniform bound for each lower row

Choose d below κ. When all ordinals below κ inject into one
smaller ordinal, choose d to dominate that ordinal. Stop the row
at h before the first higher layer small over d. Otherwise a
single ordinal not injecting into h already bounds the row.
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

set_predicate SourceHeight_d / sourceHeightMorass_m (d κ h) in M :=
  ⟪d ∈ h ∧ Formula.satisfies_isLimitOrdinal_iff(h) ∧ (Same_d(h,κ) ∨ h ∈ κ)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate RawLabel_d / rawLabelMorass_m (ω κ θ d h β) in M using I :=
  ⟪SourceHeight_d(d,κ,h) ∧ β ∈ θ ∧ (h ∈ κ → β ∈ κ) ∧
    SmallLimit_d(ω,h,β) ∧ ∀ η ∈ β, h ∈ η → ¬ SmallLayer_d(ω,d,η)⟫

theoremₛ SmallLimit_d.bounds_size (sm : SmallLimit_d (pairs Z) ω h β)
    (xb : M.mem x β) : M.CardinalLessOrEqual (pairs Z) x h := by
  obtain ⟨_,_,m,_,_,_,_,_,u⟩ := sm.2.2 _ xb
  obtain ⟨f,_,g⟩ := u _ m
  exact ⟨f,g⟩

theoremₛ RawLabel_d.sm (h' : RawLabel_d (pairs Z) ω κ θ d h β) :
    SmallLimit_d (pairs Z) ω h β := h'.2.2.2.1

theoremₛ RawLabel_d.earlier (b : RawLabel_d (pairs Z) ω κ θ d h β)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (ab : M.mem α β) (sm : SmallLimit_d (pairs Z) ω h α) :
    RawLabel_d (pairs Z) ω κ θ d h α :=
  ⟨b.1,ht.1.transitive _ b.2.1 _ ab,fun hk => base.ord.transitive _ (b.2.2.1 hk) _ ab,
    sm,fun _ m => b.2.2.2.2 _ (b.sm.2.1.transitive _ ab _ m)⟩

theoremₛ raw_top (base : Base Z ω κ) (dk : M.mem d κ) (bt : M.mem β θ)
    (sm : SmallLimit_d (pairs Z) ω κ β) : RawLabel_d (pairs Z) ω κ θ d κ β := by
  refine ⟨⟨dk,base.lim,.inl rfl⟩,bt,fun kk =>
    (KP.mem_irrefl_d (ZF.modelsKP Z) _ kk).elim,sm,?_⟩
  rintro η _ kn ⟨_,_,_,_,_,a⟩
  obtain ⟨f,_,g⟩ := a _ kn
  exact (few_mem Z dk).strict base.reg.isCardinal ⟨f,g⟩

theoremₛ label_bound (base : Base Z ω κ) (all : ∀ x : M.Domain, L_d x) (θ : M.Domain) :
    ∃ d, M.mem ω d ∧ M.mem d κ ∧ ∀ h, M.mem h κ →
      ∃ b, M.mem b κ ∧ ∀ β, RawLabel_d (pairs Z) ω κ θ d h β → M.mem β b := by
  classical
  by_cases ex : ∃ y, M.mem y κ ∧ ∀ x, M.mem x κ → M.CardinalLessOrEqual (pairs Z) x y
  · obtain ⟨y,yk,g⟩ := ex
    obtain ⟨d,dk,wd,yd⟩ := higher Z base.lim base.wk yk
    have yd' := ZF.exists_inclusionInjection Z (pairs Z) ((base.ord.mem dk).transitive _ yd)
    obtain ⟨C,c,p⟩ := small_layer_club_of_bound base dk wd
      (fun x m => smaller Z (g x m) yd') all
    refine ⟨d,wd,dk,?_⟩
    intro h hk
    obtain ⟨η,nk,nc,hn⟩ := (Square.club_iff.mpr c).2.1 _ hk
    obtain ⟨b,bk,nb⟩ := base.lim.2.2 _ nk
    refine ⟨b,bk,?_⟩
    intro β r
    rcases base.ord.compare_eq_l Z.1 (r.2.2.1 hk) nk with eq|bn|n
    · exact eq.symm ▸ nb
    · exact (base.ord.mem bk).transitive _ nb _ bn
    exact (r.2.2.2.2 _ n hn (p _ nc)).elim
  obtain ⟨d,dk,wd⟩ := base.lim.2.2 _ base.wk
  refine ⟨d,wd,dk,?_⟩
  intro h hk
  have miss : ∃ x, M.mem x κ ∧ ¬ M.CardinalLessOrEqual (pairs Z) x h := by
    apply Classical.byContradiction
    intro n
    exact ex ⟨h,hk,fun x m => Classical.byContradiction (fun r => n ⟨x,m,r⟩)⟩
  obtain ⟨x,xk,n⟩ := miss
  obtain ⟨b,bk,xb⟩ := base.lim.2.2 _ xk
  refine ⟨b,bk,?_⟩
  intro β r
  rcases base.ord.compare_eq_l Z.1 (r.2.2.1 hk) xk with eq|l|l
  · exact eq.symm ▸ xb
  · exact (base.ord.mem bk).transitive _ xb _ l
  exact (n (r.sm.bounds_size l)).elim

end InfinitaryCombinatorics.Jensen.Morass
