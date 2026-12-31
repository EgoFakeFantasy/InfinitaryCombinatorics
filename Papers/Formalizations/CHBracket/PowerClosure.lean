import Formalizations.CHBracket.IndexedGraphs
import Formalizations.CHBracket.PowerEvaluation

/-!
# Closure in the first and subsequent ultrapowers

For each entry choose one representative. Apply the source's closure to
their graphs. The image of that single sequence under j, read at the
old indices and then at κ, supplies the desired sequence in the target.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower.Source
variable (S : Source κ)

theorem fixes {x : Z} (m : x ∈ K κ) : S.j x = x := by
  obtain ⟨i,rfl⟩ := entries.mp m
  exact S.fixed i

theorem closedOn {I : Type} {A : Z} (h : A ∈ S.world.U) (x : I → Z)
    (inj : Function.Injective x) (span : ∀ z, z ∈ A ↔ ∃ i, x i = z)
    (small : ∀ i, x i ∈ K κ)
    (c : ∀ g : I → Z, (∀ i, g i ∈ S.W.U) →
        ZFSet.range (fun i => (x i).pair (g i)) ∈ S.W.U)
    (f : I → Z) (m : ∀ i, f i ∈ S.world.U) :
    ZFSet.range (fun i => (x i).pair (f i)) ∈ S.world.U := by
  choose a e using fun i => S.elems.mp (m i)
  let G := ZFSet.range fun i => (x i).pair (a i).code
  have g : G ∈ S.W.U := c _ fun i => (a i).graph
  have old (i : I) {t : Z} (u : t ∈ S.world.U) :
      (x i).pair t ∈ S.j G ↔ S.j (a i).code = t := by
    have val : ∀ z ∈ S.W.U, (x i).pair z ∈ G ↔ (a i).code = z := by
      intro z _
      simp only [G,ZFSet.mem_range,ZFSet.pair_inj,inj.eq_iff,exists_eq_left]
    have q := S.embedding.functionValue g (World.down S.k (small i)) (a i).graph val u
    change (S.j (x i)).pair t ∈ S.j G ↔ S.j (a i).code = t at q
    rwa [S.fixes (small i)] at q
  let p : Test 4 := .ex (.both (.edge 3 2 0) (.edge 0 4 1))
  refine World.indexed h span p ![S.j G,K κ]
    (by intro i; fin_cases i <;> [exact S.maps g; exact S.xbase]) f m ?_
  intro i y hy
  change (∃ t ∈ S.world.U, (x i).pair t ∈ S.j G ∧ (K κ).pair y ∈ t) ↔ f i = y
  rw [← e i,← S.seed_value _ hy]
  constructor
  · rintro ⟨t,u,b,v⟩
    rwa [(old i u).mp b]
  exact fun v => ⟨_,S.maps (a i).graph,(old i (S.maps (a i).graph)).mpr rfl,v⟩

theorem closedAt (i : Stage κ) (c : ∀ f : Iio i → Z, (∀ t, f t ∈ S.W.U) → seq i f ∈ S.W.U)
    (f : Iio i → Z) (m : ∀ t, f t ∈ S.world.U) : seq i f ∈ S.world.U :=
  S.closedOn (World.down S.xbase (entry i)) (fun a : Iio i => idx a.val)
    (idx_inj.comp Subtype.val_injective) (fun _ => below) (fun _ => entry _) c f m

theorem omegaClosed : S.world.omegaClosed := by
  let x (i : ℕ) : Z := Ordinal.toZFSet i
  have inj : Function.Injective x := Ordinal.toZFSet_injective.comp Nat.cast_injective
  have belowK : Ordinal.omega0 < κ.ord := by
    have l := ord_lt_ord.mpr S.unc
    rwa [ord_aleph0] at l
  have h : Ordinal.omega0.toZFSet ∈ S.world.U :=
    World.down S.xbase (Ordinal.toZFSet_mem_toZFSet_iff.mpr belowK)
  have span (z : Z) : z ∈ Ordinal.omega0.toZFSet ↔ ∃ i, x i = z := by
    rw [Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨α,b,rfl⟩
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp b
      exact ⟨n,rfl⟩
    exact fun ⟨n,e⟩ => ⟨_,Ordinal.natCast_lt_omega0 n,e⟩
  exact S.closedOn h x inj span (fun i => Ordinal.toZFSet_mem_toZFSet_iff.mpr
    ((Ordinal.natCast_lt_omega0 i).trans belowK)) S.closed

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
