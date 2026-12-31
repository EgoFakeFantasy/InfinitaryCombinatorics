import BlockTests
import OmegaSplit

/-! From uniform interval tests to simultaneous splitting, with countable exceptions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BlockSplitting
variable {w X N b B R D V J F K H G L i y x n j a f g z h k m c Y S P A δ γ α : M.Domain}

variable (M : Structure.{u}) in
set_predicate Tail_d / tail_m (w Y c j k x) in M :=
  ⟪∀ a ∈ w, k ∈ a → entry_sat_l(j,a,Y) → color_sat_l(c,x,a)⟫

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate TailLabel_d / tailLabel_m (w Y p x) in M using I :=
  ⟪∃ c q j k, kpair_sat_l(p,c,q) ∧ kpair_sat_l(q,j,k) ∧ tail_sat_l(w,Y,c,j,k,x)⟫

private set_predicate TailFibre_d / tailFibre_m (w Y X p A) in M using I :=
  ⟪∀ x, x ∈ A ↔ x ∈ X ∧ TailLabel_d(w,Y,p,x)⟫
end

include Z in
/-- A monochromatic tail on one infinite row imposes a uniform
interval test on all sets having that same tail. -/
theoremₛ tail_test (hw : M.IsOmega w) (rows : ManyRows_d M w Y)
    (hj : M.mem j w) (hk : M.mem k w)
    (tail : ∀ x, M.mem x A → Tail_d M w Y c j k x) : Defect_d M w c A := by
  intro i hi
  obtain_dep ⟨l,hl,il,kl⟩ := above_two Z hw hi hk
  obtain_dep ⟨a,ha,la,ja⟩ := rows j hj l hl
  obtain_dep ⟨n,sa,hn⟩ := hw.1.2 a ha
  have tr := ((hw.isOrdinal kp).mem ha).transitive l la
  exact ⟨n,hn,fun x hx => ⟨a,sa.predecessor_mem,tr i il,tail x hx a ha (tr k kl) ja⟩⟩

/-- Even for a full internal sequence of infinite sets there are at
most countably many exceptions. Use triples (colour, row, threshold). -/
theoremₛ exceptions (hw : M.IsOmega w) (thin : Thin_d pairs w X)
    (rows : ManyRows_d M w Y) (bad : ∀ x, M.mem x S → M.mem x X ∧ ¬ RowColours_d M w Y x) :
    M.CardinalLessOrEqual pairs S w := by
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtainₛ W,sq := ⟪w × w⟫ using pairs
  obtainₛ E,prod := ⟪w × W⟫ using pairs
  have count := ZF.countable_product_l pairs zf hw refl
    (ZF.countable_product_l pairs zf hw refl refl sq) prod
  obtainₛ P,py := ⟪𝒫(X)⟫
  obtainₛ F,fn,law := ⟪p ∈ E ↦ A ∈ P | tailFibre_sat_l(w,Y,X,p,A)⟫ using pairs
  case total =>
    intro p _
    obtainₛ A,test := ⟪x ∈ X | tailLabel_sat_l(w,Y,p,x)⟫ using pairs
    exact ⟨A,test⟩
  case unique =>
    intro p _ B H one two
    exact Z.1.eq_of_same_members B H (fun x => (one x).trans (two x).symm)
  case bound =>
    intro p A _ test
    exact (py A).mpr (fun x hx => ((test x).mp hx).1)
  apply countable_cover Z hw count fn
  · intro p A pa
    obtain ⟨hp,test⟩ := (law p A).mp pa
    obtain_dep ⟨c,hc,q,hq,cq⟩ := (prod p).mp hp
    obtain_dep ⟨j,hj,k,hk,jk⟩ := (sq q).mp hq
    refine thin c hc A (fun x hx => ((test x).mp hx).1) (tail_test Z hw rows hj hk ?_)
    intro x hx
    obtain_dep ⟨d,r,l,n,dr,ln,tail⟩ := ((test x).mp hx).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cq dr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M jk ln
    exact tail
  intro x hx
  obtain ⟨hxX,no⟩ := bad x hx
  apply Classical.byContradiction
  intro none
  have avoid c (hc : M.mem c w) j (hj : M.mem j w) k (hk : M.mem k w) :
      ¬ Tail_d M w Y c j k x := by
    intro tail
    obtain_dep ⟨q,jk⟩ := (pairs).total j k
    obtain_dep ⟨p,cq⟩ := (pairs).total c q
    obtain_dep ⟨A,_,pa⟩ := fn.2.2 p
      ((prod p).mpr ⟨c,hc,q,(sq q).mpr ⟨j,hj,k,hk,jk⟩,cq⟩)
    exact none ⟨p,A,pa,(((law p A).mp pa).2 x).mpr ⟨hxX,c,q,j,k,cq,jk,tail⟩⟩
  apply no
  intro j hj k hk
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨l,so,hl⟩ := hw.1.2 o ho
  constructor
  · apply Classical.byContradiction
    intro miss
    exact avoid l hl j hj k hk fun a ha ka ja =>
      ⟨fun h => (h o so.predecessor_mem).elim,fun ax => (miss ⟨a,ha,ka,ax,ja⟩).elim⟩
  apply Classical.byContradiction
  intro miss
  exact avoid o ho j hj k hk fun a ha ka ja =>
    ⟨fun _ => Classical.byContradiction fun na => miss ⟨a,ha,ka,na,ja⟩,fun _ => empty⟩

theoremₛ omega_split (hw : M.IsOmega w) (thin : Thin_d pairs w X)
    (large : ¬ M.CardinalLessOrEqual pairs X w) (sub : ∀ x, M.mem x X → M.MemberSubset x w) :
    OmegaSplit_d M w X := by
  refine ⟨sub,fun Y rows => ?_⟩
  apply Classical.byContradiction
  intro miss
  exact large (exceptions Z hw thin rows (fun x hx => ⟨hx,fun both => miss ⟨x,hx,both⟩⟩))

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
