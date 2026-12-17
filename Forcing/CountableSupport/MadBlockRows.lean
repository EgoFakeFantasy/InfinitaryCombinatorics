import MadBlockTest
import MadIdealTrace

/-! One member simultaneously meets each positive row infinitely often. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r f e t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

private set_predicate MissTail_d / missTail_m (w R p a) in M :=
  ⟪∃ j k, kpair_sat_l(p,j,k) ∧ ∀ m ∈ w, k ∈ m → entry_sat_l(j,m,R) → ¬ m ∈ a⟫

private set_predicate Exceptions_d / exceptions_m (w A R p Y) in M :=
  ⟪∀ a, a ∈ Y ↔ a ∈ A ∧ MissTail_d(w,R,p,a)⟫

end

/-- Countably many members may miss a given tail. Apply this to
the countable product of the row and cutoff indices. The witness
is one member of the family, hence also gives a tightness witness. -/
theoremₛ one_hit (hw : M.IsOmega w) (large : ¬ M.CardinalLessOrEqual pairs A w)
    (keep : Protected_d pairs w A) : OneHit_d pairs w A := by
  intro R pos
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtainₛ W,prod := ⟪w × w⟫ using pairs
  have count := ZF.countable_product_l pairs zf hw refl refl prod
  obtainₛ P,py := ⟪𝒫(A)⟫
  obtainₛ F,fn,law := ⟪p ∈ W ↦ Y ∈ P | exceptions_sat_l(w,A,R,p,Y)⟫ using pairs
  case total =>
    intro p _
    obtainₛ Y,test := ⟪a ∈ A | missTail_sat_l(w,R,p,a)⟫
    exact ⟨Y,test⟩
  case unique =>
    intro p _ X Y h g
    exact Z.1.eq_of_same_members X Y (fun x => (h x).trans (g x).symm)
  case bound =>
    intro p Y _ test
    exact (py Y).mpr (fun a ha => ((test a).mp ha).1)
  apply Classical.byContradiction
  intro fail
  apply large
  apply BlockSplitting.countable_cover Z hw count fn
  · intro p Y py
    obtain ⟨hp,test⟩ := (law p Y).mp py
    obtain_dep ⟨j,hj,k,hk,jk⟩ := (prod p).mp hp
    refine keep Y (fun a ha => ((test a).mp ha).1) ?_
    rintro L la ⟨t,ht,cap⟩ i hi
    obtain_dep ⟨r,hr,ir,kr⟩ := above_two Z hw hi hk
    obtain_dep ⟨m,hm,rm,jm,out⟩ := pos j hj r hr t ht L la cap
    obtain_dep ⟨n,sn,hn⟩ := hw.1.2 m hm
    have tr := ((hw.isOrdinal kp).mem hm).transitive r rm
    refine ⟨n,hn,fun a ha => ⟨m,sn.predecessor_mem,tr i ir,?_,out⟩⟩
    obtain_dep ⟨u,v,uv,miss⟩ := ((test a).mp ha).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M jk uv
    exact miss m hm (tr k kr) jm
  intro a ha
  apply Classical.byContradiction
  intro none
  refine fail ⟨a,ha,fun j hj k hk => ?_⟩
  apply Classical.byContradiction
  intro miss
  obtain_dep ⟨p,jk⟩ := (pairs).total j k
  obtain_dep ⟨Y,_,py⟩ := fn.2.2 p ((prod p).mpr ⟨j,hj,k,hk,jk⟩)
  exact none ⟨p,Y,py,(((law p Y).mp py).2 a).mpr
    ⟨ha,j,k,jk,fun m hm km jm ma => miss ⟨m,hm,km,ma,jm⟩⟩⟩

theoremₛ maximal (hw : M.IsOmega w) (large : ¬ M.CardinalLessOrEqual pairs A w)
    (keep : Protected_d pairs w A) (size : M.CardinalLessOrEqual pairs w A)
    (inf : ∀ a, M.mem a A → InfiniteReal_d M w a)
    (ad : ∀ a, M.mem a A → ∀ b, M.mem b A → MeetsInf_d M w a b → a = b) :
    MadFamily_d pairs w A ∧ Tight_d pairs w A := by
  have hit := one_hit Z hw large keep
  have mad : MadFamily_d pairs w A := ⟨size,inf,ad,fun _ h => maximal_of_one_hit Z hw hit h⟩
  exact ⟨mad,tight_of_one_hit Z hw mad hit⟩

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
