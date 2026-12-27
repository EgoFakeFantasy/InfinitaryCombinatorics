import Formalizations.CHBracket.RamseyTests

/-!
# From one subset of κ to a family of κ graphs

A single parameter codes the triples (index, argument, value). The
pairing rank can be tested inside every κ-model by the preceding
absoluteness proof. No extra parameter principle is assumed.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}} {n : ℕ}

namespace Test

def ranked (k a x y : Fin n) : Test n :=
  (rankPair.sub ![k,a,x,y]).read
    (fun W ρ => rankPair.eval W ![ρ k,ρ a,ρ x,ρ y]) (by
      intro W ρ _
      have h : ρ ∘ ![k,a,x,y] = ![ρ k,ρ a,ρ x,ρ y] := by
        funext i
        fin_cases i <;> rfl
      change rankPair.eval W (ρ ∘ ![k,a,x,y]) ↔ _
      rw [h])

/-- Stack before the first quantifier: value, input, index, parameter, κ. -/
def coded : Test 5 :=
  .exIn 4 (.both (ranked 5 0 2 1)
    (.exIn 5 (.both (ranked 6 0 4 1) (.mem 0 5))))

def Recognizes (W : World) (u : ℵ₀ < κ) : Prop :=
  ∀ a x y : Stage κ, rankPair.eval W ![K κ,idx a,idx x,idx y] ↔ codec u (x,y) = a

theorem coded_of_ranks {W : World} (u : ℵ₀ < κ) (r : Recognizes W u) (i a b : Stage κ) (A : Z) :
    coded.eval W (Fin.cons (idx b) (Fin.cons (idx a) ![idx i,A,K κ])) ↔
      idx (codec u (i,codec u (a,b))) ∈ A := by
  change (∃ v ∈ K κ, rankPair.eval W ![K κ,v,idx a,idx b] ∧
    ∃ w ∈ K κ, rankPair.eval W ![K κ,w,idx i,v] ∧ w ∈ A) ↔ _
  unfold Recognizes at r
  simp only [exK,r,exists_eq_left']

theorem coded_iff (M : KModel κ) (u : ℵ₀ < κ) (i a b : Stage κ) (A : Z) :
    coded.eval M.W (Fin.cons (idx b) (Fin.cons (idx a) ![idx i,A,K κ])) ↔
      idx (codec u (i,codec u (a,b))) ∈ A :=
  coded_of_ranks u (rankPair_iff M u) i a b A

end Test

theorem decodeGraphs {T : Type 1} (w : T → World) (u : ℵ₀ < κ)
    (sources : ∀ A : Z, A ⊆ K κ →
      ∃ t, A ∈ (w t).U ∧ K κ ∈ (w t).U ∧ Test.Recognizes (w t) u)
     {Y : Type} (s : #Y ≤ κ)
    (f : Y → Stage κ → Stage κ) :
    ∃ C : T, ∀ y, graph (f y) ∈ (w C).U := by
  obtain ⟨b⟩ : Nonempty (Y ↪ Stage κ) := s.trans_eq (mk_ord_toType κ).symm
  let c := codec u
  let v (x : Y × Stage κ) := idx (c (b x.1,c (x.2,f x.1 x.2)))
  let A := ZFSet.range v
  have sub : A ⊆ K κ := by
    intro x hx
    obtain ⟨t,rfl⟩ := ZFSet.mem_range.mp hx
    exact entry _
  obtain ⟨C,m,a,r⟩ := sources A sub
  refine ⟨C,fun y => World.graph_of a Test.coded ![idx (b y),A,K κ] ?_ (f y) ?_⟩
  · intro i
    fin_cases i <;> [exact World.down a (entry _); exact m; exact a]
  intro i j
  rw [Test.coded_of_ranks u r]
  change idx (c (b y,c (i,j))) ∈ ZFSet.range v ↔ _
  simp only [ZFSet.mem_range,v,idx_inj.eq_iff,c.injective.eq_iff,Prod.mk.injEq,
    b.injective.eq_iff,Prod.exists]
  constructor
  · rintro ⟨a,d,rfl,rfl,e⟩
    exact e
  exact fun e => ⟨_,_,rfl,rfl,e⟩

theorem graphs (h : IsStronglyRamsey κ) {Y : Type} (s : #Y ≤ κ)
    (f : Y → Stage κ → Stage κ) :
    ∃ C : Witness κ, ∀ y, graph (f y) ∈ C.W.U := by
  refine decodeGraphs (fun C : Witness κ => C.W) h.1 ?_ s f
  intro A p
  obtain ⟨C,m⟩ := h.2 A p
  exact ⟨C,m,C.base,Test.rankPair_iff C.toKModel h.1⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
