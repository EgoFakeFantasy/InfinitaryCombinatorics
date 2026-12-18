import LaverVisit

/-! An internal sequence of progressively longer finite lists. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Laver
open YesMetaZFC.SetTheory.Descriptive Miller
variable {ω S A T B R p q r t s v u x D : M.Domain}
local_alias "order" => TreeFactor.TreeOrder_d (M := M) test ω A T S
local_alias "aux" => Miller.Poset_d pairs ω B R S
variable {X Y F J Q K L C W H E c a b i j k n l d f g h z y o P w : M.Domain}

structure Play (I : kpair_convention_l.Interpretation M) (ω S A T H F J z E X : M.Domain) : Prop where
  fn : M.IsSetFunctionFromTo I E ω X
  stage : ∀ i L, Entry_d M i L E → Batch_d I ω S A T H F z i L
  next : ∀ i j L K, M.SuccessorOf j i → Entry_d M i L E → Entry_d M j K E → Visits_d I ω J i L K
  chain : ∀ i j L K, M.mem i j → Entry_d M i L E → Entry_d M j K E → Refines_d I ω L K

/-- Preserve all trunks and refine the union of the lists between
any two stages, including nonstandard gaps. -/
theoremₛ play (hw : M.IsOmega ω) (pos : order) (m : aux)
    (tab : Bounding.Table M ω A T H) (valid : Narrow.Valid M a H)
    (fa : Narrow.Positive_d pairs ω a) (fn : M.IsSetFunctionFromTo pairs F ω ω)
    (colors : Stem.Colors pairs ω J) (hp : M.mem p A) (tr : Trunk_d pairs ω p z)
    (empty : ∀ x, ¬ M.mem x o) (ho : M.mem o ω) :
    ∃ E X L, Play pairs ω S A T H F J z E X ∧ Entry_d M o L E ∧
      ∀ j r, Entry_d M j r L → M.MemberSubset r p := by
  obtain_dep ⟨L,init,sub⟩ := initial_batch Z hw pos m tab valid fa hp tr ho fn
  let ρ := ((((((((Definable.nilEnv ω).push ω).push S).push A).push T).push H).push F).push z).push J
  let φ : BinarySchema 8 := {
    code := closedₛ batch_m (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest }
  have rel i L : φ.denote ρ i L ↔ Batch_d pairs ω S A T H F z i L :=
    readₛ batch_sat_l pairs Z.1 ((ρ.push i).push L) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest
  let ψ : UnarySchema (8+2) := {
    code := closedₛ visits_m (.bound 10) (.bound 3) (.bound 2) (.bound 1) .newest }
  have move i L K : ψ.denote ((ρ.push i).push L) K ↔ Visits_d pairs ω J i L K :=
    readₛ visits_sat_l pairs Z.1 (((ρ.push i).push L).push K)
      (.bound 10) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X,E,seq,start,st,step⟩ := ZFC.class_indexed_choice_l pairs Z φ ψ ρ hw empty
    ((rel o L).mpr init) (by
      intro i j L hi ij ok
      obtain_dep ⟨K,good,more⟩ := visit Z hw pos m tab valid fa fn colors hi ij ((rel i L).mp ok)
      exact ⟨K,(rel j K).mpr good,(move i L K).mpr more⟩)
  have adv i j L K ij il jk := (move i L K).mp (step i j L K ij il jk)
  let η := (Definable.nilEnv ω).push ω
  let χ : BinarySchema 1 := {code := closedₛ refines_m (.bound 2) (.bound 1) .newest}
  have read L K : χ.denote η L K ↔ Refines_d pairs ω L K :=
    readₛ refines_sat_l pairs Z.1 ((η.push L).push K) (.bound 2) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf χ η hw seq (by
    intro U V W _ _ _ uv vw
    have a := (read U V).mp uv
    have b := (read V W).mp vw
    refine (read U W).mpr ⟨fun i t it => b.1 i t (a.1 i t it),?_⟩
    intro j s js
    obtain_dep ⟨k,q,kq,sq⟩ := b.2 j s js
    obtain_dep ⟨i,r,ir,qr⟩ := a.2 k q kq
    exact ⟨i,r,ir,go sq qr⟩) (by
    intro i j L K ij il jk
    exact (read L K).mpr (adv i j L K ij il jk).1)
  exact ⟨E,X,L,⟨seq,fun i K ik => (rel i K).mp (st i K ik),adv,
    fun i j L K ij il jk => (read L K).mp (chain i j L K ij il jk)⟩,start,sub⟩

end Laver
end InfinitaryCombinatorics.CountableSupport
