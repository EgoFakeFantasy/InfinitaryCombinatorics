import Formalizations.CHBracket.CommonTables

/-!
# The original measure on the first ultrapower

The two models have the same subsets of κ. To check completeness,
normality and weak amenability for sequences *in the ultrapower*,
pull back the entire incidence relation, then collect its sections
in the original source. This keeps the outer and inner orders of
the product measure separate.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower.Source
variable (S : Source κ)

theorem rowsBack (g : S.Listed) {A : Z} (b : A ∈ S.W.U) {I : Type} (x : I → Stage κ)
    (inj : Function.Injective x) (span : ∀ z, z ∈ A ↔ ∃ i, idx (x i) = z)
    (v : I → Set (Stage κ))
    (h : ZFSet.range (fun i => (idx (x i)).pair (subsetCode (v i))) ∈ S.world.U) :
    ZFSet.range (fun i => (idx (x i)).pair (subsetCode (v i))) ∈ S.W.U := by
  let G := ZFSet.range (fun i => (idx (x i)).pair (subsetCode (v i)))
  let p : Test 3 := .ex (.both (.edge 3 2 0) (.mem 1 0))
  let R := ZFSet.pairSep (fun a b => p.eval S.world ![b,a,G]) (K κ) (K κ)
  have r : R ∈ S.world.U :=
    World.relation S.xbase S.xbase p ![G] (by intro i; fin_cases i; exact h)
      (fun _ => ZFSet.mem_pairSep)
  have m : R ∈ S.W.U := by
    refine S.tableBack g r ?_
    intro z hz
    obtain ⟨a,u,c,t,e,_⟩ := ZFSet.mem_pairSep.mp hz
    exact ⟨_,u,_,t,e⟩
  have row (i : I) : {j | rowOf R (x i) j} = v i := by
    ext j
    change (idx (x i)).pair (idx j) ∈ R ↔ j ∈ v i
    rw [ZFSet.mem_pairSep]
    constructor
    · rintro ⟨a,_,c,_,e,y,_,d,hj⟩
      obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
      obtain ⟨l,eq⟩ := ZFSet.mem_range.mp (show (idx (x i)).pair y ∈ G from d)
      obtain ⟨u,rfl⟩ := ZFSet.pair_inj.mp eq
      obtain rfl := inj (idx_inj u)
      exact mem_code.mp hj
    intro m
    have u : (idx (x i)).pair (subsetCode (v i)) ∈ G := ZFSet.mem_range.mpr ⟨i,rfl⟩
    exact ⟨_,entry _,_,entry _,rfl,_,(World.components h u).2,u,mem_code.mpr m⟩
  have t := World.series b S.k m x span
  simp_rw [row] at t
  exact t

theorem seriesBack (g : S.Listed) {v : Stage κ → Set (Stage κ)}
    (h : seriesCode v ∈ S.world.U) : seriesCode v ∈ S.W.U :=
  S.rowsBack g S.k id Function.injective_id (fun _ => entries) v h

def secondMeasure (g : S.Listed) : ModelMeasure S.world κ where
  large := S.d.large
  internal A h := S.forward (code_subset _) (S.d.internal A h)
  proper := S.d.proper
  total := S.d.total
  mono A h B m := S.d.mono A h B (S.backward (code_subset _) m)
  inter := S.d.inter
  ultra A m := S.d.ultra A (S.backward (code_subset _) m)
  free := S.d.free
  complete i v h := S.d.complete i v (S.rowsBack g (S.seed.src i) Subtype.val
    Subtype.val_injective (fun _ => below) v h)
  amenable v h := S.forward (code_subset _) (S.d.amenable v (S.seriesBack g h))

theorem secondNormal (g : S.Listed) : (S.secondMeasure g).Normal :=
  fun v h => S.normal v (S.seriesBack g h)

def second (g : S.Listed) : Source κ :=
  ⟨S.unc,S.world,S.xbase,S.orders_image,S.omegaClosed,S.secondMeasure g,S.secondNormal g⟩

theorem sameFilter (g : S.Listed) : (S.second g).U = S.U := rfl

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
