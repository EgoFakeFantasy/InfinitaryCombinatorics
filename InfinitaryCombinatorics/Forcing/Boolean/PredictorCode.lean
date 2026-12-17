import InfinitaryCombinatorics.Forcing.Boolean.PredictionTable
import InfinitaryCombinatorics.Forcing.Boolean.InfiniteRows

/-! A predictor consists of an infinite domain and a total table on
finite words, including the unique empty word. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]


section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)
set_predicate WordSet_d / wordSet_m (w W) in M using I :=
  ⟪∀ t, t ∈ W ↔ ∃ n ∈ w, Formula.satisfies_isFunctionFromTo_iff(t,n,w)⟫

set_predicate Predictor_d / predictor_m (w W p) in M using I :=
  ⟪∃ d t, OrderedPairConvention.Interpretation.satisfies_code_iff(p,d,t) ∧
    d ⊆ w ∧ large_sat_l(w,d) ∧ Formula.satisfies_isFunctionFromTo_iff(t,W,w)⟫
end

theorem pair_components (p : Name B) :
    ∃ d t : Name B, ∀ V : Point B, ∀ a b, V.pairs.Codes (V.proj p) a b →
      V.proj d = a ∧ V.proj t = b := by
  let r := fun (V : Point B) x => ∃ y, V.pairs.Codes (V.proj p) x y
  let event (x : Name B) := ⨆ y, code p x y
  have read (x : Name B) : Reads (event x) (fun V => r V (V.proj x)) :=
    Reads.ex (p := code p x) (R := fun V y => V.pairs.Codes (V.proj p) (V.proj x) y) (code_reads p x)
  obtain ⟨d,hd⟩ := maximum event (Reads.respects (p := event) (R := r) read)
  obtain ⟨t,ht⟩ := maximum (code p d) (Reads.respects (p := code p d)
    (R := fun V y => V.pairs.Codes (V.proj p) (V.proj d) y) (code_reads p d))
  refine ⟨d,t,?_⟩
  intro V a b h
  apply V.pairs.injective _ h
  apply (code_reads _ _ _ V).mp
  rw [ht]
  change V.holds (event d)
  rw [hd]
  exact (Reads.ex (p := event) (R := r) read V).mpr ⟨a,b,h⟩

def predictor (p : PredictorCode B) := ordered (real p.1) (table p.2)

def predRegion (p : Name B) := value ((args words p).push naturals)
  (predictor_m (.bound 0) (.bound 1) (.bound 2))

theorem pred_reads (p : Name B) :
    Reads (predRegion p) (fun V => Predictor_d V.pairs (V.proj naturals) (V.proj words) (V.proj p)) := by
  intro V
  unfold predRegion
  rw [← V.truth,predictor_sat_l V.pairs V.extensional]
  rfl

def repairPredictor (p : Name B) : PredictorCode B :=
  (completeBits (pair_components p).choose,repairTable (pair_components p).choose_spec.choose)

theorem Point.predictor_eq (U : Point B) (p : Name B)
    (h : Predictor_d U.pairs (U.proj naturals) (U.proj words) (U.proj p)) :
    U.proj p = U.proj (predictor (repairPredictor p)) := by
  obtain ⟨a,b,hc,sub,large,fn⟩ := h
  obtain ⟨ea,eb⟩ := (pair_components p).choose_spec.choose_spec U a b hc
  subst a b
  have hd := U.complete_eq _ sub large
  have ht := U.table_eq _ fn
  apply U.pairs.unique _ (U.ordered_code _ _)
  rw [hd,ht] at hc
  exact hc

def predictorCode : FullCode B (PredictorName (B := B)) where
  obj V := Predictor_d V.pairs (V.proj naturals) (V.proj words)
  region := predRegion
  read := pred_reads
  encode := predictor
  valid V p hp := by
    refine ⟨_,_,V.ordered_code _ _,V.real_subset _,?_,V.table_fn hp.2⟩
    apply (large_reads _ V).mp
    rw [bits_real,infiniteValue_iff.mpr hp.1]
    exact V.top
  repair := repairPredictor
  total p := ⟨complete_infinite _,repair_table_valid _⟩
  recover V p := V.predictor_eq p

end InfinitaryCombinatorics.Forcing.Boolean
