import InfinitaryCombinatorics.Forcing.Boolean.Naturals
import InfinitaryCombinatorics.Forcing.Boolean.SmallFamilies
import InfinitaryCombinatorics.Forcing.BaireNames

/-! A partition name as an actual internal function. Pair codes are chosen
by fullness for the Kuratowski convention used by YesMetaZFC. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

def code (p x y : Name B) : B :=
  value ((args x y).push p) (kpair_convention_l.code (.bound 0) (.bound 1) (.bound 2))

theorem code_reads (p x y : Name B) :
    Reads (code p x y) (fun U => U.pairs.Codes (U.proj p) (U.proj x) (U.proj y)) := by
  intro U
  unfold code
  rw [← U.truth, U.pairs.satisfies_code_iff]
  rfl

theorem exists_ordered (x y : Name B) :
    ∃ p : Name B, ∀ U : Point B, U.pairs.Codes (U.proj p) (U.proj x) (U.proj y) := by
  let R := fun (U : Point B) a => U.pairs.Codes a (U.proj x) (U.proj y)
  let v := fun p => code p x y
  obtain ⟨p,h⟩ := maximum v (Reads.respects (p := v) (R := R) (fun z => code_reads z x y))
  refine ⟨p, fun U => (code_reads p x y U).mp ?_⟩
  change U.holds (v p)
  rw [h]
  exact (Reads.ex (p := v) (R := R) (fun z => code_reads z x y) U).mpr (U.pairs.total _ _)

def ordered (x y : Name B) := Classical.choose (exists_ordered x y)

theorem Point.ordered_code (U : Point B) (x y : Name B) :
    U.pairs.Codes (U.proj (ordered x y)) (U.proj x) (U.proj y) :=
  Classical.choose_spec (exists_ordered x y) U

def node (i : ℕ × ℕ) : Name B := ordered (num i.1) (num i.2)

def graph (v : ℕ → ℕ → B) : Name B :=
  .mk (ℕ × ℕ) node (fun i => v i.1 i.2)

theorem entry_graph (x y : Name B) (v : ℕ → ℕ → B) :
    entry x y (graph v) = ⨆ i : ℕ × ℕ, v i.1 i.2 ⊓ code (node i) x y := by
  have h := Reads.boundedEx node (fun i => v i.1 i.2)
    (p := fun p => code p x y)
    (R := fun U p => U.pairs.Codes p (U.proj x) (U.proj y)) (fun p => code_reads p x y)
  have e (U : Point B) := (entry_reads x y (graph v) U).trans
    ((exists_congr fun _ => and_comm).trans (h U).symm)
  exact le_antisymm (le_of_points fun U => (e U).mp) (le_of_points fun U => (e U).mpr)

def rows (x : Name B) (n m : ℕ) := entry (num n) (num m) x

theorem rows_graph (v : ℕ → ℕ → B) : rows (graph v) = v := by
  funext n m
  rw [rows, entry_graph]
  refine le_antisymm (iSup_le fun i => le_of_points fun U h => ?_)
    (le_iSup_of_le (n,m) (le_inf le_rfl (le_of_points fun U _ =>
      (code_reads _ _ _ U).mpr (U.ordered_code _ _))))
  rw [U.inf, code_reads] at h
  obtain ⟨a,b⟩ := U.pairs.injective (U.ordered_code (num i.1) (num i.2)) h.2
  simpa only [U.num_injective a, U.num_injective b] using h.1

namespace Point
variable (U : Point B)

theorem graph_on (v : ℕ → ℕ → B) :
    U.model.IsSetRelationOn U.pairs (U.proj (graph v)) (U.proj naturals) := by
  let p (z : Name B) := ⨆ n : ℕ, ⨆ m : ℕ, code z (num n) (num m)
  let R := fun (V : Point B) z =>
    ∃ a, V.model.mem a (V.proj naturals) ∧
      ∃ b, V.model.mem b (V.proj naturals) ∧ V.pairs.Codes z a b
  have hp (z : Name B) : Reads (p z) (fun V => R V (V.proj z)) :=
    Reads.someOf num (p := fun a => ⨆ m, code z a (num m))
      (R := fun V a => ∃ b, V.model.mem b (V.proj naturals) ∧ V.pairs.Codes (V.proj z) a b)
      fun a => Reads.someOf num (p := fun b => code z a b)
        (R := fun V b => V.pairs.Codes (V.proj z) (V.proj a) b) fun b => code_reads z a b
  have valid (z) (hz : U.model.mem z (U.proj (graph v))) : R U z := by
    obtain ⟨a,rfl⟩ := U.onto z
    apply (hp a U).mp
    apply U.mono ((U.mem _ _).mp hz)
    refine iSup_le fun i => le_of_points fun V h => ?_
    rw [V.inf, ← V.eq] at h
    apply (hp a V).mpr
    have e : V.proj a = V.proj (node i) := h.2
    rw [e]
    exact ⟨_,V.num_mem i.1,_,V.num_mem i.2,V.ordered_code _ _⟩
  constructor
  · intro z hz
    obtain ⟨a,_,b,_,hc⟩ := valid z hz
    exact ⟨a,b,hc⟩
  · rintro a b ⟨z,hz,h⟩
    obtain ⟨x,hx,y,hy,hc⟩ := valid z h
    obtain ⟨rfl,rfl⟩ := U.pairs.injective hz hc
    exact ⟨hx,hy⟩

theorem graph_function {v : ℕ → ℕ → B} (hv : PartitionName v) :
    U.model.IsSetFunctionFromTo U.pairs (U.proj (graph v)) (U.proj naturals) (U.proj naturals) := by
  have onGraph := U.graph_on v
  have total : ∀ a, U.model.mem a (U.proj naturals) →
      ∃ b, U.model.mem b (U.proj naturals) ∧ U.model.PairMember U.pairs a b (U.proj (graph v)) := by
    have r := Reads.allOf num (p := fun x => ⨆ m, entry x (num m) (graph v))
      (R := fun V a => ∃ b, V.model.mem b (V.proj naturals) ∧
        V.model.PairMember V.pairs a b (V.proj (graph v))) fun x =>
      Reads.someOf num (p := fun y => entry x y (graph v))
        (R := fun V b => V.model.PairMember V.pairs (V.proj x) b (V.proj (graph v)))
        fun y => entry_reads x y _
    apply (r U).mp
    change U.holds (⨅ n, ⨆ m, rows (graph v) n m)
    simp only [rows_graph, hv.1, iInf_const, U.top]
  refine ⟨⟨onGraph.1, ?_⟩, ?_, total⟩
  · intro a b c
    obtain ⟨x,rfl⟩ := U.onto a
    obtain ⟨y,rfl⟩ := U.onto b
    obtain ⟨z,rfl⟩ := U.onto c
    intro hy hz
    apply (U.eq _ _).mpr
    apply U.mono ((U.inf _ _).mpr ⟨(entry_reads x y _ U).mpr hy,(entry_reads x z _ U).mpr hz⟩)
    rw [entry_graph, entry_graph, iSup_inf_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => le_of_points fun V h => ?_
    simp only [V.inf] at h
    obtain ⟨a,b⟩ := V.pairs.injective (V.ordered_code (num i.1) (num i.2)) ((code_reads _ _ _ V).mp h.1.2)
    obtain ⟨c,d⟩ := V.pairs.injective (V.ordered_code (num j.1) (num j.2)) ((code_reads _ _ _ V).mp h.2.2)
    have e := V.num_injective (a.trans c.symm)
    have k : i.2 = j.2 := by
      by_contra n
      have w := (V.inf _ _).mpr ⟨h.1.1,h.2.1⟩
      rw [e, hv.2 _ _ _ n] at w
      exact V.bot w
    rw [← V.eq, ← b, ← d, k]
  · intro a
    exact ⟨fun ha => by obtain ⟨b,_,h⟩ := total a ha; exact ⟨b,h⟩,
      fun ⟨b,h⟩ => (onGraph.2 a b h).1⟩

end Point
end InfinitaryCombinatorics.Forcing.Boolean
