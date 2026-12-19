import Width
import YesMetaZFC.SetTheory.Ideal.CardinalSquareTransfer

/-! # From increasing maps to exact ranks

The original Jensen development records shortness by an increasing map.
The square predicate in YesMetaZFC uses the collapse of each row. The
comparison below works for arbitrary ordinal bounds, including zero.
It is also used to shorten rows by pulling back along their ranks. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {κ θ β C S F τ r a i : M.Domain}

abbrev pairs (Z : M.Models ZF) := kp_pair_l (ZF.modelsKP Z)

theoremₛ limit_iff (ho : M.IsOrdinal θ) (ht : M.mem β θ) :
    Acc θ θ β ↔ M.IsLimitOrdinal β := by
  constructor
  · rintro ⟨_,ne,unb⟩
    exact ⟨ho.mem ht,ne,fun x hx => (unb x hx).imp fun _ h => ⟨h.1,h.2.2⟩⟩
  · rintro ⟨_,ne,unb⟩
    refine ⟨ht,ne,fun x hx => ?_⟩
    obtain ⟨y,hy,xy⟩ := unb x hx
    exact ⟨y,hy,ho.transitive β ht y hy,xy⟩

theoremₛ limits (Z : M.Models ZF) (θ : M.Domain) (ho : M.IsOrdinal θ) :
    ∃ S, Limits θ S := by
  obtainₛ S, read := ⟪t ∈ θ | Formula.satisfies_isLimitOrdinal_iff(t)⟫
  refine ⟨S,fun t => (read t).trans ⟨fun h => (limit_iff ho h.1).mpr h.2,?_⟩⟩
  exact fun h => ⟨h.1,(limit_iff ho h.1).mp h⟩

theoremₛ acc_iff (h : M.mem a β) : Acc C β a ↔ Oc_acc_d C a := by
  constructor
  · rintro ⟨_,⟨x,hx⟩,unb⟩
    obtain ⟨y,hy,yc,_⟩ := unb x hx
    exact ⟨⟨y,hy,yc⟩,fun v hv => (unb v hv).imp fun _ g => ⟨g.1,g.2.2,g.2.1⟩⟩
  · rintro ⟨⟨x,hx,_⟩,unb⟩
    exact ⟨h,⟨x,hx⟩,fun v hv => (unb v hv).imp fun _ g => ⟨g.1,g.2.2,g.2.1⟩⟩

theoremₛ club_iff : ClubIn C β ↔ Oc_club_d β C := by
  constructor
  · rintro ⟨sub,unb,cl⟩
    refine ⟨⟨sub,fun a ha acc => ?_⟩,fun x hx => (unb x hx).imp fun _ g => g.2⟩
    obtain ⟨_,ne,cof⟩ := (acc_iff ha).mpr acc
    exact cl a ha ne cof
  · rintro ⟨⟨sub,cl⟩,unb⟩
    exact ⟨sub,fun x hx => (unb x hx).imp fun y g => ⟨sub y g.1,g⟩,
      fun a ha ne cof => cl a ha ((acc_iff ha).mp ⟨ha,ne,cof⟩)⟩

/-- If an increasing map ever lies below the rank, the least offending
value would already be the rank of a point with smaller image. -/
theoremₛ rank_le (Z : M.Models ZF) (ko : M.IsOrdinal κ)
    (short : Short κ C) (rank : Or_subset_rank_d (pairs Z) C τ r) :
    M.MemberSubset τ κ := by
  obtain ⟨f,ff,inc⟩ := short
  obtainₛ B, bad := ⟪y ∈ κ | ∃ a i, rd_entry0_sat_l(a,y,f) ∧ rd_entry0_sat_l(a,i,r) ∧ y ∈ i⟫
  have no : ¬ ∃ y, M.mem y B := by
    intro ne
    obtain ⟨y,hy,min⟩ := ko.least_eq_l Z.1 (fun y h => ((bad y).mp h).1) ne
    obtain ⟨yk,a,i,ay,ai,yi⟩ := (bad y).mp hy
    obtain ⟨x,xc,xa,xy⟩ := (rank.2.2 a i ai y).mp yi
    obtain ⟨v,vk,xv⟩ := ff.2.1 x xc
    have vy := inc x a v y xa xv ay
    have vb := (bad v).mpr ⟨vk,x,y,xv,xy,vy⟩
    exact (min v vb).elim (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) y (eq ▸ vy))
      (fun yv => KP.mem_irrefl_d (ZF.modelsKP Z) y ((ko.mem yk).transitive v vy y yv))
  intro i it
  obtain ⟨a,ac,ai⟩ := rank.2.1.2 i it
  obtain ⟨y,yk,ay⟩ := ff.2.1 a ac
  exact (KP.ordinal_trichotomy_l (ZF.modelsKP Z) (rank.1.mem it) (ko.mem yk)).elim
    (fun e => e.symm ▸ yk) (fun h => ko.transitive y yk i
      (h.resolve_right (fun yi => no ⟨y,(bad y).mpr ⟨yk,a,i,ay,ai,yi⟩⟩)))

theoremₛ short_of_rank (Z : M.Models ZF) (le : M.MemberSubset τ κ)
    (rank : Or_subset_rank_d (pairs Z) C τ r) : Short κ C := by
  have f := fn0_of_function_l (ZF.modelsKP Z) rank.2.1.1.1
  exact ⟨r,f.mono_target_l le,fun a b i j ab ai bj =>
    (rank.2.2 b j bj i).mpr ⟨a,(f.bound_l ai).1,ab,ai⟩⟩

theoremₛ short_iff_rank (Z : M.Models ZF) (ko : M.IsOrdinal κ)
    (bo : M.IsOrdinal β) (sub : M.MemberSubset C β) :
    Short κ C ↔ ∃ τ r, M.MemberSubset τ κ ∧ Or_subset_rank_d (pairs Z) C τ r := by
  constructor
  · intro short
    obtain ⟨τ,r,rank⟩ := or_subset_rank_l (pairs Z) Z bo sub
    exact ⟨τ,r,rank_le Z ko short rank,rank⟩
  · rintro ⟨_,_,le,rank⟩
    exact short_of_rank Z le rank

end InfinitaryCombinatorics.Jensen.Square
