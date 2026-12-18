import CategoryDoubleMatch

/-! A family of cofinal matchers yields a nonmeager set of no larger size. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}
open WidthCoding

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PairSolves_d / pairSolves_m (w S J E T v x) in M using I :=
  ⟪∀ g q K, kpair_sat_l(v,g,q) → entry_sat_l(g,K,T) → solves_sat_l(w,S,J,E,K,q,x)⟫

/-- A family that meets every function on arbitrarily late trials
cannot be countable. -/
theoremₛ hitting_large (hw : M.IsOmega w) (hit : Hitting_d pairs w Q) :
    ¬ M.CardinalLessOrEqual pairs Q w := by
  intro small
  obtain_dep ⟨k,one⟩ := ZF.exists_hartogsNumber zf pairs w
  have wk := (one.2 w (hw.isOrdinal kp)).mpr
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
  obtain_dep ⟨g,fg,all⟩ := countable_bounds Z hw one w Q wk small hit.1
  obtain_dep ⟨q,hq,agreement⟩ := hit.2 g fg
  obtain_dep ⟨m,hm,after⟩ := all q hq
  obtain_dep ⟨i,hi,mi,b,_,ib,id⟩ := agreement m hm
  exact KP.mem_irrefl_d kp b (after i hi mi b b ib id)

theoremₛ hitting_square (hw : M.IsOmega w) (hit : Hitting_d pairs w Q)
    (prod : M.IsCartesianProduct pairs W Q Q) : M.CardinalLessOrEqual pairs W Q := by
  obtain_dep ⟨c,card⟩ := ZFC.cardinal_rep_l pairs Z Q
  obtain_dep ⟨i,hi⟩ := card.2.symm zf pairs
  obtain_dep ⟨j,hj⟩ := card.2
  have inf : M.IsInfiniteCardinal pairs w c := by
    refine ⟨card.1,?_⟩
    rcases KP.ordinal_trichotomy_l kp card.1.1 (hw.isOrdinal kp) with eq | lt | gt
    · subst c
      exact ZF.exists_inclusionInjection zf pairs (fun _ h => h)
    · obtain_dep ⟨l,hl⟩ := ZF.exists_inclusionInjection zf pairs
        ((hw.isOrdinal kp).transitive.memberSubset lt)
      exact (hitting_large Z hw hit (ZF.exists_compositionInjection zf pairs hi.1 hl)).elim
    exact ZF.exists_inclusionInjection zf pairs (card.1.1.transitive.memberSubset gt)
  have cap : M.CardinalLessOrEqual pairs Q c := ⟨i,hi.1⟩
  obtain_dep ⟨p,hp⟩ := ZF.infinite_product_l pairs zf hw inf cap cap prod
  exact ZF.exists_compositionInjection zf pairs hp hj.1

/-- Two copies of the same family suffice. The second member is
chosen only after the first one determines which trials are good. -/
theoremₛ positive_of_hits (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ord : M.IsOrdinal k) (hit : Hitting_d pairs w Q) (size : M.CardinalLessOrEqual pairs Q k) :
    ∃ X, M.CardinalLessOrEqual pairs X k ∧ BaireCategory.Positive_d M w S N X := by
  obtain_dep ⟨J,plan⟩ := schedule Z hw space.1
  obtain_dep ⟨E,code⟩ := codes Z hw
  obtain_dep ⟨f,ff,defaultMove⟩ := fallback Z hw space plan
  obtain_dep ⟨T,table,law⟩ := select_envelopes Z hw space ff hit.1
  obtainₛ W,prod := ⟪Q × Q⟫ using pairs
  obtain_dep ⟨i,hi⟩ := hitting_square Z hw hit prod
  obtain_dep ⟨j,hj⟩ := size
  have cap := ZF.exists_compositionInjection zf pairs hi hj
  let ρ := (((((Definable.nilEnv w).push w).push S).push J).push E).push T
  let φ : BinarySchema 5 := {
    code := closedₛ pairSolves_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel v x : φ.denote ρ v x ↔ PairSolves_d pairs w S J E T v x :=
    readₛ pairSolves_sat_l pairs Z.1 ((ρ.push v).push x)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,read⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := W) (Y := N) (by
    intro v hv
    obtain_dep ⟨g,hg,q,hq,key⟩ := (prod v).mp hv
    obtain_dep ⟨K,gK⟩ := (table.2.1 g).mp hg
    obtain_dep ⟨x,hx,ok⟩ := solve_tests Z hw space plan code (law g K gK) ff defaultMove
      (hit.1 q hq)
    refine ⟨x,hx,(rel v x).mpr ?_⟩
    intro a b L ab aL
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key ab
    exact table.1.2 _ K L gK aL ▸ ok)
  obtainₛ X,ran := ⟪ranₛ(F)⟫
  refine ⟨X,small_range Z ord cap fn.1 fn.2.1 ran,?_,?_⟩
  · intro x hx
    obtain_dep ⟨v,vx⟩ := (ran x).mp hx
    exact fn.output_mem_of_pairMember vx
  rintro ⟨R,dense,miss⟩
  obtain_dep ⟨H,hh,test⟩ := first_test Z hw space plan dense
  obtain_dep ⟨g,hg,first⟩ := hit.2 H ((space.2 H).mp hh)
  obtain_dep ⟨K,gK⟩ := (table.2.1 g).mp hg
  obtain_dep ⟨l,hl,next⟩ := second_test Z hw space code (law g K gK) ff defaultMove test first
  obtain_dep ⟨q,hq,second⟩ := hit.2 l ((space.2 l).mp hl)
  obtain_dep ⟨v,key⟩ := (pairs).total g q
  obtain_dep ⟨x,vx⟩ := (fn.2.1 v).mp ((prod v).mpr ⟨g,hg,q,hq,key⟩)
  exact miss x ((ran x).mpr ⟨v,vx⟩)
    ((rel v x).mp (read v x vx) g q K key gK R l next second)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
