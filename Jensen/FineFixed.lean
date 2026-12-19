import FineCuts

/-! # Fixed points of initial hulls

We can test a fixed point using any closed superset of the generators.
The fixed points in β disappear above the threshold b at the first
singularizing location. Proper initial segments still have arbitrarily
large fixed points. No regularity of β is assumed. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r X Y β p q i j b c x y a : M.Domain}

theorem sub_id (x : M.Domain) : M.MemberSubset x x := fun _ => id

theorem sub_comp (h : M.MemberSubset x y) (g : M.MemberSubset y a) : M.MemberSubset x a :=
  fun t ht => g t (h t ht)

theorem sub_eq (Z : M.Models ZF) (h : M.MemberSubset x y) (g : M.MemberSubset y x) : x = y :=
  Z.1.eq_of_same_members _ _ (fun u => ⟨h u,g u⟩)

theorem or_sub (ho : M.IsOrdinal y) (l : x = y ∨ M.mem x y) : M.MemberSubset x y :=
  l.elim (fun e => e ▸ sub_id x) (ho.transitive x)

theorem sub_of_not_lt (Z : M.Models ZF) (xo : M.IsOrdinal x) (yo : M.IsOrdinal y)
    (h : ¬ M.mem y x) : M.MemberSubset x y := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) xo yo with eq|xy|yx
  · subst y; exact sub_id _
  · exact yo.transitive _ xy
  · exact (h yx).elim

theorem lt_of_not_sub (Z : M.Models ZF) (xo : M.IsOrdinal x) (yo : M.IsOrdinal y)
    (h : ¬ M.MemberSubset y x) : M.mem x y :=
  Classical.byContradiction fun n => h (sub_of_not_lt Z yo xo n)

theorem sub_lt (Z : M.Models ZF) (xo : M.IsOrdinal x)
    (h : M.MemberSubset x y) (l : M.mem y a) (ao : M.IsOrdinal a) : M.mem x a := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) xo (ao.mem l) with eq|xy|yx
  · exact eq.symm ▸ l
  · exact ao.transitive y l x xy
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) y (h y yx)).elim

set_predicate Incl_d / incl_m (x y) in M := ⟪Formula.satisfies_subset_iff(x,y)⟫

set_predicate Fix_d / fix_m (B s β p i) in M :=
  ⟪∃ Y, Contains_d(B,s,i,p,p,Y) ∧ ∀ x ∈ β, x ∈ Y → x ∈ i⟫

set_predicate Loss_d / loss_m (B s β p b) in M :=
  ⟪b ∈ β ∧ ∀ i ∈ β, Formula.satisfies_subset_iff(b,i) → ¬ Fix_d(B,s,β,p,i)⟫

set_predicate Threshold_d / threshold_m (B s β p b) in M :=
  ⟪Loss_d(B,s,β,p,b) ∧ ∀ c ∈ b, ¬ Loss_d(B,s,β,p,c)⟫

set_predicate Abundant_d / abundant_m (B s β p) in M :=
  ⟪∀ b ∈ β, ∃ i ∈ β, Formula.satisfies_subset_iff(b,i) ∧ Fix_d(B,s,β,p,i)⟫

set_predicate First_d / first_m (B s β p b i) in M :=
  ⟪i ∈ β ∧ Formula.satisfies_subset_iff(b,i) ∧ Fix_d(B,s,β,p,i) ∧
    ∀ j ∈ i, Formula.satisfies_subset_iff(b,j) → ¬ Fix_d(B,s,β,p,j)⟫

theoremₛ Fix_d.shrink (f : Fix_d B s β p i) (ts : M.MemberSubset t s)
    (qp : M.MemberSubset q p) : Fix_d B t β q i := by
  obtain ⟨X,d,sub⟩ := f
  exact ⟨X,⟨d.1,sub_comp qp d.2.1,sub_comp qp d.2.1,d.2.2.2.1,d.2.2.2.2.mono ts⟩,sub⟩

theoremₛ Hull_d.fix_iff (h : Hull_d U B s i p p X) :
    Fix_d B s β p i ↔ ∀ x, M.mem x β → M.mem x X → M.mem x i := by
  constructor
  · rintro ⟨Y,d,sub⟩ x xb hx
    exact sub x xb (h.2.2 Y d x hx)
  exact fun f => ⟨X,h.2.1,f⟩

theoremₛ threshold_ex (Z : M.Models ZF) (bo : M.IsOrdinal β) (l : Loss_d B s β p b) :
    ∃ c, Threshold_d B s β p c := by
  obtainₛ D, d := ⟪c ∈ β | Loss_d(B,s,β,p,c)⟫
  obtain ⟨c,cd,min⟩ := bo.least_eq_l Z.1 (fun x hx => ((d x).mp hx).1)
    ⟨b,(d b).mpr ⟨l.1,l⟩⟩
  refine ⟨c,((d c).mp cd).2,?_⟩
  intro a ac la
  have le := or_sub (bo.mem la.1) (min a ((d a).mpr ⟨la.1,la⟩))
  exact KP.mem_irrefl_d (ZF.modelsKP Z) a (le a ac)

theoremₛ Threshold_d.unique (Z : M.Models ZF) (bo : M.IsOrdinal β)
    (h : Threshold_d B s β p b) (g : Threshold_d B s β p c) : b = c := by
  rcases bo.compare_eq_l Z.1 h.1.1 g.1.1 with e|bc|cb
  · exact e
  · exact (g.2 b bc h.1).elim
  · exact (h.2 c cb g.1).elim

theoremₛ abundant_iff : Abundant_d B s β p ↔ ¬ ∃ b, Loss_d B s β p b := by
  constructor
  · rintro h ⟨b,bb,l⟩
    obtain ⟨i,ib,bi,f⟩ := h b bb
    exact l i ib bi f
  intro n b bb
  apply Classical.byContradiction
  exact fun no => n ⟨b,bb,fun i ib bi f => no ⟨i,ib,bi,f⟩⟩

theoremₛ first_ex (Z : M.Models ZF) (bo : M.IsOrdinal β) (bb : M.mem b β)
    (a : Abundant_d B s β p) : ∃ i, First_d B s β p b i := by
  obtainₛ D, d := ⟪x ∈ β | Incl_d(b,x) ∧ Fix_d(B,s,β,p,x)⟫
  obtain ⟨i,id',min⟩ := bo.least_eq_l Z.1 (fun x hx => ((d x).mp hx).1)
    ((a b bb).imp fun x h => (d x).mpr h)
  obtain ⟨ib,bi,f⟩ := (d i).mp id'
  refine ⟨i,ib,bi,f,?_⟩
  intro j ji bj g
  have jb := bo.transitive i ib j ji
  have le := or_sub (bo.mem jb) (min j ((d j).mpr ⟨jb,bj,g⟩))
  exact KP.mem_irrefl_d (ZF.modelsKP Z) j (le j ji)

theoremₛ First_d.le (Z : M.Models ZF) (bo : M.IsOrdinal β) (h : First_d B s β p b i)
    (jb : M.mem j β) (bj : M.MemberSubset b j) (f : Fix_d B s β p j) :
    M.MemberSubset i j :=
  sub_of_not_lt Z (bo.mem h.1) (bo.mem jb) fun ji => h.2.2.2 j ji bj f

theoremₛ First_d.mono (Z : M.Models ZF) (bo : M.IsOrdinal β) (h : First_d B s β p b i)
    (g : First_d B t β p b j) (st : M.MemberSubset s t) : M.MemberSubset i j :=
  h.le Z bo g.1 g.2.1 (g.2.2.1.shrink st (sub_id p))

theoremₛ First_d.unique (Z : M.Models ZF) (bo : M.IsOrdinal β) (h : First_d B s β p b i)
    (g : First_d B s β p b j) : i = j :=
  sub_eq Z (h.mono Z bo g (sub_id _)) (g.mono Z bo h (sub_id _))

end InfinitaryCombinatorics.Jensen.Fine
