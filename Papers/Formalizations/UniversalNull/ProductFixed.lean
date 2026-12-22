import Formalizations.UniversalNull.ReverseBirth
import Formalizations.UniversalNull.Preservation

/-! Computing the fixed algebra on the ordinary product side of the
birth construction. We only need trivial fixed points in the first
factor and density of rectangles. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Compression
variable {U Y K H q u : M.Domain}

section
variable (J : kpair_convention_l.Interpretation M)
set_predicate Pure_d / pure_m (A R z Y G K) in M using J :=
  ⟪(∀ q ∈ Y, ∀ x, moves_sat_l(G,q,x) → x ∈ Y) ∧
    ∀ y ∈ Y, y ∈ K → ¬ Formula.satisfies_extensionalEq_iff_eq(y,z) →
      ∀ a ∈ A, entry_sat_l(a,y,R)⟫

set_predicate ProductFixed_d / productFixed_m () bound in M using J :=
  ⟪∀ A R z Y U G K, BooleanZF.cba_sat_l(A,R,z) → action_sat_l(A,R,G,K) →
    old_sat_l(A,R,z,Y) → old_sat_l(A,R,z,U) → U ⊆ K → Pure_d(A,R,z,Y,G,K) →
    product_sat_l(A,R,z,Y,U) → Formula.satisfies_extensionalEq_iff_eq(K,U)⟫
end

theoremₛ saturate_rectangle (alg : BooleanZF.Cba_d pairs A R z)
    (act : Action_d pairs A R G K) (forest : Old_d pairs A R z Y)
    (pureF : Pure_d pairs A R z Y G K) (hq : M.mem q Y)
    (hu : M.mem u K) (rect : BooleanZF.Meet_d pairs A R q u d) (ne : d ≠ z) :
    Ceiling_d M R K d u := by
  have qa := forest.1 q hq
  obtain_dep ⟨p,pk,⟨L,read,sup⟩,least⟩ := orbit_projection Z alg act qa
  have py := forest.2.1 L (fun y hy => pureF.1 q hq y ((read y).mp hy)) p sup
  have qp := (least p pk).mp (alg.order.refl p sup.1)
  have dp := alg.order.trans d q p rect.1 qa sup.1
    (BooleanZF.meet_bounds_d pairs alg.order rect).1 qp
  have pn : p ≠ z := fun e => ne
    (alg.order.antisymm d z rect.1 alg.bot_mem (e ▸ dp) (alg.bot_le d rect.1))
  exact restrict_fixed Z alg act qa (p := p) ⟨pk,least⟩ hu
    (pureF.2 p py pk pn u ((act.2.2.2.2 u).mp hu).1) rect

/-- The fixed part is determined by any complete subalgebra of fixed
elements which is order dense in its positive cone. -/
theoremₛ dense_fixed (alg : BooleanZF.Cba_d pairs A R z) (act : Action_d pairs A R G K)
    (labels : Old_d pairs A R z U) (sub : M.MemberSubset U K)
    (dense : ∀ x, M.mem x K → x ≠ z → ∃ u, M.mem u U ∧ u ≠ z ∧ ent u x R) :
    K = U := by
  refine Z.1.eq_of_same_members K U fun x => ⟨?_,sub x⟩
  intro hx
  have xa := ((act.2.2.2.2 x).mp hx).1
  obtain_dep ⟨s,hs,sx,greatest⟩ := floor_exists Z alg labels xa
  have sa := labels.1 s hs
  obtain_dep ⟨n,neg⟩ := alg.imp s z sa alg.bot_mem
  obtain_dep ⟨r,cut⟩ := alg.meet x n xa neg.1
  have rz : r = z := by
    apply Classical.byContradiction
    intro rn
    have nk := sub n (labels.2.2.2 s hs n neg)
    obtain_dep ⟨p,pk,_,least⟩ := orbit_projection Z alg act cut.1
    have pa := ((act.2.2.2.2 p).mp pk).1
    obtain ⟨rx,rn'⟩ := BooleanZF.meet_bounds_d pairs alg.order cut
    have eq := alg.order.antisymm p r pa cut.1
      ((cut.2 p pa).mpr ⟨(least x hx).mpr rx,(least n nk).mpr rn'⟩)
      ((least p pk).mp (alg.order.refl p pa))
    obtain_dep ⟨u,hu,ne,ur⟩ := dense r (eq ▸ pk) rn
    have ua := labels.1 u hu
    exact ne (alg.toBoolean_d.disjoint_l pairs sa ua neg
      (greatest u hu (alg.order.trans u r x ua cut.1 xa ur rx))
      (alg.order.trans u r n ua cut.1 neg.1 ur rn'))
  have xs := (alg.toBoolean_d.neg_test_l pairs xa sa neg cut).mpr rz
  exact (alg.order.antisymm s x sa xa sx xs) ▸ hs

theoremₛ product_fixed_in_model : ProductFixed_d pairs := by
  intro A R z Y U G K alg act forest labels sub pureF prod
  refine dense_fixed Z alg act labels sub ?_
  intro r hr rn
  obtain_dep ⟨q,hq,u,hu,d,rect,ne,dr⟩ := prod.2 r ((act.2.2.2.2 r).mp hr).1 rn
  have proj := saturate_rectangle Z alg act forest pureF hq (sub u hu) rect ne
  refine ⟨u,hu,?_,(proj.2 r hr).mpr dr⟩
  intro eq
  have du := (BooleanZF.meet_bounds_d pairs alg.order rect).2
  exact ne (alg.order.antisymm d z rect.1 alg.bot_mem (eq ▸ du) (alg.bot_le d rect.1))

def productFixed : Sentence := ⟨productFixed_m,productFixed_m_freeClosed⟩

theoremₛ derives_productFixed : Derives ZFC productFixed := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let J := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (productFixed_sat_l J z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (product_fixed_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
