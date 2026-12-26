import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Rows

/-! # Club from the first cofinal window

The range is already closed. Its order type is bounded by the
ordinal of first success, even if the sequence has repetitions.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}

variable {β χ a b : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ window_club_at (cl : Rd_closed_d X) (fg : M.IsSetFunctionFromTo I G X X)
    (ff : M.IsSetFunctionFromTo I F X X)
    (sx : M.MemberSubset s X) (dx : M.MemberSubset D X)
    (px : M.mem p X) (ix : M.MemberSubset i X) (li : M.IsLimitOrdinal i)
    (ob : M.IsOrdinal β) (ic : M.MemberSubset i χ)
    (prior : ∀ t, M.mem t i → ∀ K, WindowHull (M := M) X G F s D p t K → ¬ M.MemberSubset β K)
    (hit : WindowHull (M := M) X G F s D p i H) (bh : M.MemberSubset β H)
    (down : ∀ j, M.mem j i → ∀ K, WindowHull (M := M) X G F s D p j K →
      ∀ y, M.mem y β → M.mem y K → M.MemberSubset y K) :
    ∃ C, ShortClub I χ β C ∧
      ∀ y, M.mem y C ↔ ∃ j, M.mem j i ∧ WindowRow (M := M) X G F s D p β j y := by
  obtainₛ (point) L,fn,read := ⟪j ∈ i ↦ a ∈ β | WindowRow(X,G,F,s,D,p,β,j,a)⟫ using I
  case value =>
    intro j ji
    haveₛ⟨K,u⟩ := window_exists Z cl fg ff sx dx px
      (show M.MemberSubset j X from fun z zj => ix z (li.1.transitive _ ji _ zj))
    haveₛ⟨a,ab,row⟩ := u.row Z ob (down j ji K u) (prior j ji K u)
    exact ⟨a,ab,row,fun _ t => row.unique Z t⟩
  have at' j a (ja : Rd_entry_d j a L) := ((read j a).mp ja).2
  have seq : M.IsOrdinalValuedSequence I L i := ⟨⟨li.1,fn.1,fn.2.1⟩,
    fun _ _ _ h => ob.mem (fn.output_mem_of_pairMember h)⟩
  have mono {u v x y} (uv : M.mem u v) (ux : Rd_entry_d u x L) (vy : Rd_entry_d v y L) :
      M.MemberSubset x y :=
    (at' u x ux).mono (at' v y vy) ((li.1.mem (fn.input_mem_of_pairMember vy)).transitive _ uv)
  have nd : M.IsNondecreasingOrdinalSequence I L i := by
    refine ⟨seq,fun u _ v _ uv x y ux vy => ?_⟩
    have xb := fn.output_mem_of_pairMember ux
    have yb := fn.output_mem_of_pairMember vy
    exact (ob.compare_eq_l Z.1 xb yb).elim Or.inl fun z =>
      .inr (z.resolve_right fun yx => KP.mem_irrefl_d k y (mono uv ux vy _ yx))
  have cont : M.IsContinuousOrdinalSequence I L i := by
    refine ⟨seq,?_⟩
    rintro v vi y ⟨lv,vy⟩
    obtainₛ g,res := ⟪L ↾ v⟫ using I
    have sub := li.1.transitive v vi
    obtainₛ R,r := ⟪ranₛ(g)⟫ via res.isSetFunctionFromTo fn sub
    refine ⟨g,R,res,r,fun x => ⟨fun xy => ?_,?_⟩⟩
    · haveₛ⟨j,jv,cover⟩ := (at' _ _ vy).limit Z cl fg ff sx dx px
        (fun z h => ix _ (sub _ h)) lv x xy
      haveₛ⟨b,_,jb⟩ := fn.2.2 j (sub j jv)
      exact ⟨b,(r b).mpr ⟨j,(res.2 j b).mpr ⟨jv,jb⟩⟩,cover b (at' _ _ jb)⟩
    rintro ⟨b,br,xb⟩
    haveₛ⟨j,jb⟩ := (r b).mp br
    haveₛ⟨jv,jl⟩ := (res.2 j b).mp jb
    exact mono jv jl vy x xb
  obtainₛ C,ran := ⟪ranₛ(L)⟫ via fn
  have sub : M.MemberSubset C β := fun x h => ((ran x).mp h).elim fun _ jx => fn.output_mem_of_pairMember jx
  have un : Oc_unbounded_d β C := by
    intro x xb
    haveₛ⟨j,ji,K,u,xk⟩ := (hit.limit Z cl ff px ix li fg sx dx x).mp (bh x xb)
    haveₛ⟨y,_,jy⟩ := fn.2.2 j ji
    haveₛ⟨T,t,view⟩ := at' j y jy
    exact ⟨y,(ran y).mpr ⟨j,jy⟩,(view x).mpr ⟨xb,u.unique Z t ▸ xk⟩⟩
  haveₛ⟨τ,r,rank⟩ := or_subset_rank_l I Z ob sub
  refine ⟨C,⟨oc_nondecreasing_range_l I Z nd cont ran ob sub un,
    τ,r,rank,fun x h => ic x ((nd.range_l I Z ran rank).2 x h)⟩,?_⟩
  intro y
  exact (ran y).trans (exists_congr fun j => read j y)
theoremₛ window_club (cl : Rd_closed_d X) (fg : M.IsSetFunctionFromTo I G X X)
    (ff : M.IsSetFunctionFromTo I F X X)
    (sx : M.MemberSubset s X) (dx : M.MemberSubset D X)
    (px : M.mem p X) (ix : M.MemberSubset i X) (li : M.IsLimitOrdinal i)
    (ob : M.IsOrdinal β) (ic : M.MemberSubset i χ)
    (prior : ∀ t, M.mem t i → ¬ Fills (M := M) X G F s D β t)
    (hit : WindowHull (M := M) X G F s D p i H) (bh : M.MemberSubset β H)
    (down : ∀ j, M.mem j i → ∀ K, WindowHull (M := M) X G F s D p j K →
      ∀ y, M.mem y β → M.mem y K → M.MemberSubset y K) :
    ∃ C, ShortClub I χ β C ∧
      ∀ y, M.mem y C ↔ ∃ j, M.mem j i ∧ WindowRow (M := M) X G F s D p β j y := by
  exact window_club_at Z cl fg ff sx dx px ix li ob ic
    (fun j ji K u bk => prior j ji ⟨p,px,K,u,bk⟩) hit bh down

end InfinitaryCombinatorics.DoddJensen.Guessing
