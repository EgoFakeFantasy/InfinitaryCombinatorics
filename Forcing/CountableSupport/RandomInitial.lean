import RandomHull
import RandomBarrier

/-! Code every entry of an arbitrary sequence of conditions, tables and column counts as a position. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "pool" => Pool_d pairs w S A B T D Q E J x k N I
local_alias "spaceD" => Arena_d pairs w A Q D
local_alias "playSeq" => Play pairs w S A T B R Q N I V o σ X H U p z
local_alias "fused" => Miller.Fusion M S H q
local_alias "schedule" => M.IsSetInjectionFromTo pairs σ N w
local_alias "prepared" => Ready M w S A T Q N

variable (M : Structure.{u}) in
set_predicate Seed_d / seed_m (F i z) in M :=
  ⟪∃ a p H l t h, entry_sat_l(i,a,F) ∧ tag_sat_l(a,p,H,l) ∧ tag_sat_l(z,t,p,h) ∧
    ∀ j ∈ l, entry_sat_l(j,H,h)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Seeds_d / seeds_m (w D F G) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(G,w,D) ∧
    ∀ i z, entry_sat_l(i,z,G) → seed_sat_l(F,i,z)⟫

theoremₛ triple (pr : prod V A Q) (rect : prod W V w) (ha : M.mem a W) :
    ∃ p H l, M.mem p A ∧ M.mem H Q ∧ M.mem l w ∧ Tag_d M a p H l := by
  obtain_dep ⟨b,hb,l,hl,al⟩ := (rect a).mp ha
  obtain_dep ⟨p,hp,H,hq,c⟩ := (pr b).mp hb
  exact ⟨p,H,l,hp,hq,hl,b,al,c⟩

theoremₛ triple_mem (pr : prod V A Q) (rect : prod W V w) (hp : M.mem p A)
    (hq : M.mem H Q) (hl : M.mem l w) (c : Tag_d M a p H l) : M.mem a W := by
  obtain_dep ⟨b,al,ph⟩ := c
  exact (rect a).mpr ⟨b,(pr b).mpr ⟨p,hp,H,hq,ph⟩,l,hl,al⟩

/-- The sequence may change all three parameters at each index.
Initialize every column below its prescribed length with that test. -/
theoremₛ seeds (m : aux) (trees : Trees M w S A T B) (space : spaceD)
    (pr : prod V A Q) (rect : prod W V w) (seq : func F w W) :
    ∃ G, Seeds_d pairs w D F G := by
  let ρ := (Definable.nilEnv w).push F
  let φ : BinarySchema 1 := {
    code := closedₛ seed_m (.bound 2) (.bound 1) .newest }
  have rel i z : φ.denote ρ i z ↔ Seed_d M F i z :=
    readₛ seed_sat_l M Z.1 ((ρ.push i).push z)
      (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G,fg,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := D) (by
    intro i hi
    obtain_dep ⟨a,ha,ia⟩ := seq.2.2 i hi
    obtain_dep ⟨p,H,l,hp,hq,hl,code⟩ := triple Z pr rect ha
    obtainₛ h,f,read := ⟪j ∈ l ↦ K ∈ Q | K = H⟫ using pairs
    have tr := (m.2.1 p).mp (trees.sub p hp)
    obtain_dep ⟨o,ho,_⟩ := tr.2.1
    obtain_dep ⟨t,ht,_,split⟩ := tr.2.2 o ho
    obtain_dep ⟨z,c⟩ := tag Z t p h
    exact ⟨z,(space z).mpr ⟨t,p,hp,h,c,ht,split,l,hl,f⟩,(rel i z).mpr
      ⟨a,p,H,l,t,h,ia,code,c,fun j hj => (read j H).mpr ⟨hj,rfl⟩⟩⟩)
  exact ⟨G,fg,fun i z iz => (rel i z).mp (pick i z iz)⟩

theoremₛ seeds_in (m : aux) (trees : Trees M w S A T B) (space : spaceD)
    (pr : prod V A Q) (rect : prod W V w) : OnHulls pairs w (fun N =>
      ∀ F, M.mem F N → func F w W → ∃ G, M.mem G N ∧ Seeds_d pairs w D F G) := by
  obtainₛ X,fx := ⟪w ⟶ W⟫ using pairs
  let ρ := ((Definable.nilEnv w).push w).push D
  let φ : BinarySchema 2 := {
    code := closedₛ seeds_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel F G : φ.denote ρ F G ↔ Seeds_d pairs w D F G :=
    readₛ seeds_sat_l pairs Z.1 ((ρ.push F).push G)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨C,pick⟩ := select_class Z φ ρ _ rel X (fun F hf =>
    seeds Z m trees space pr rect ((fx F).mp hf))
  exact ⟨C,fun _ _ _ hull _ cn F hf f => pick.lookup Z hull cn hf ((fx F).mpr f)⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
