import FineTransport

/-! # Condensing a closed hull at a cut

When X meets β in d, the collapse fixes d pointwise. Every earlier
cut in the image lifts to an earlier source cut. The test for being a
fixed point below d is absolute for each corresponding pair of cuts. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C : M.Domain}

structure Condensed (Z : M.Models ZF) (ω U B W s β p X d V D R t m j : M.Domain) : Prop where
  src : Basis Z ω U B W s
  dst : Basis Z ω V D R t
  dl : M.IsLimitOrdinal d
  db : M.MemberSubset d β
  hull : Hull_d U B s d p p X
  cut : ∀ x, M.mem x β → M.mem x X → M.mem x d
  sy : Sync X V j W s R t
  base : ∀ {Y T}, Copies_d j Y T → (Shut_d B Y ↔ Shut_d D T)
  tv : M.TransitiveSet V
  par : Copies_d j p m

variable {Z : M.Models ZF}

theoremₛ Condensed.id (h : Condensed Z ω U B W s β p X d V D R t m j) : FixedBy_d j d :=
  fixes_transitive Z h.sy.iso h.tv h.dl.1.transitive h.hull.2.1.1

theoremₛ Condensed.dv (h : Condensed Z ω U B W s β p X d V D R t m j) : M.MemberSubset d V :=
  h.id.copy.right h.sy.iso

theoremₛ Condensed.mv (h : Condensed Z ω U B W s β p X d V D R t m j) : M.MemberSubset m V :=
  h.par.right h.sy.iso

theoremₛ Condensed.mirror (h : Condensed Z ω U B W s β p X d V D R t m j) (pr : Projects j W s R t r v) :
    Mirror X V j B D r v := ⟨h.sy.iso,h.base,(h.sy.cut pr).toMatch⟩

theoremₛ Condensed.gen (h : Condensed Z ω U B W s β p X d V D R t m j) : Hull_d V D t d m m V :=
  (h.mirror (projects_all ..)).hull Z h.id.copy h.par h.par h.hull (copies_all h.sy.iso)
    h.dst.base.shut h.dst.top.shut

theoremₛ Condensed.fixed (h : Condensed Z ω U B W s β p X d V D R t m j) (pr : Projects j W s R t r v)
    (ic : M.MemberSubset i d) (g : Copies_d j q n) : Fix_d B r β q i ↔ Fix_d D v d n i :=
  (h.mirror pr).fixed Z h.hull.2.1.2.2.2.1 (h.hull.2.1.2.2.2.2.mono pr.src.1)
    h.dst.base.shut (h.dst.top.shut.mono pr.dst.1) h.id h.db h.cut ic g

theoremₛ Condensed.first (h : Condensed Z ω U B W s β p X d V D R t m j) (pr : Projects j W s R t r v)
    (xd : M.mem x d) (f : First_d B r β p b x) : First_d D v d m b x := by
  have le := h.dl.1.transitive _ xd
  refine ⟨xd,f.2.1,(h.fixed pr le h.par).mp f.2.2.1,?_⟩
  intro y yx by' fy
  exact f.2.2.2 y yx by' ((h.fixed pr (h.dl.1.transitive _ (le _ yx)) h.par).mpr fy)

theoremₛ Condensed.threshold (h : Condensed Z ω U B W s β p X d V D R t m j) (bo : M.IsOrdinal β) (bd : M.mem b d)
    (g : Threshold_d B u β p b) (su : M.MemberSubset s u)
    (lossAt : ∀ i, M.mem i d → M.MemberSubset b i → ¬ Fix_d B s β p i) :
    Threshold_d D t d m b := by
  refine ⟨⟨bd,fun i id' bi fi =>
    lossAt i id' bi ((h.fixed (projects_all ..) (h.dl.1.transitive _ id') h.par).mpr fi)⟩,?_⟩
  intro c cb loss
  apply g.2 c cb
  refine ⟨h.db c (h.dl.1.transitive _ bd _ cb),?_⟩
  intro i ib ci fi
  have notbi : ¬ M.MemberSubset b i := fun bi => g.1.2 i ib bi fi
  have lt : M.mem i b := lt_of_not_sub Z (bo.mem ib) (h.dl.1.mem bd) notbi
  have id' := h.dl.1.transitive _ bd _ lt
  exact loss.2 i id' ci ((h.fixed (projects_all ..) (h.dl.1.transitive _ id') h.par).mp (fi.shrink su (sub_id _)))

theoremₛ Condensed.mark (h : Condensed Z ω U B W s β p X d V D R t m j) (bx : M.mem β X) : Rd_entry_d β d j := by
  obtain ⟨y,yv,by'⟩ := h.sy.iso.function.2.1 β bx
  have eq : y = d := Z.1.eq_of_same_members _ _ fun z => by
    constructor
    · intro zy
      obtain ⟨u,uz⟩ := h.sy.iso.onto _ (h.tv y yv _ zy)
      have ub := (h.sy.iso.member _ _ _ _ uz by').mpr zy
      have ud := h.cut u ub (h.sy.iso.function.bound_l uz).1
      exact Transitions.value_unique h.sy.iso.function (h.id u ud) uz ▸ ud
    exact fun zd => (h.sy.iso.member _ _ _ _ (h.id z zd) by').mp (h.db z zd)
  subst y
  exact by'

theoremₛ Condensed.mark_iff (h : Condensed Z ω U B W s β p X d V D R t m j) (bo : M.IsOrdinal β)
    (tr : M.TransitiveSet U)
    (pull : ∀ x y, Rd_entry_d x y j → M.IsOrdinal y → M.IsOrdinal x)
    (bx : M.mem β U → M.mem β X) : M.mem β U ↔ M.mem d V := by
  refine ⟨fun bu => (h.sy.iso.function.bound_l (h.mark (bx bu))).2,?_⟩
  intro dv
  obtain ⟨x,xd⟩ := h.sy.iso.onto d dv
  have xx := (h.sy.iso.function.bound_l xd).1
  have xu := h.hull.1 x xx
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (pull x d xd h.dl.1) bo with eq|l|l
  · exact eq ▸ xu
  · have xm := h.cut x l xx
    have eq := Transitions.value_unique h.sy.iso.function (h.id _ xm) xd
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) d (eq ▸ xm)).elim
  · exact tr x xu β l

end InfinitaryCombinatorics.Jensen.Fine
