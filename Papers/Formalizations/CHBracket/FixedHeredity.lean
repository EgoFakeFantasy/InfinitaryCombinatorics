import Formalizations.CHBracket.ProductMeasure

/-!
# Fixing objects of small hereditary size

The size bound for k is internal to M₁. In particular, j(κ) need not
be a cardinal in the ambient universe. A short enumeration of a
transitive cover suffices to rule out new elements in its image.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}


namespace World

def Short (W : World) (δ H : Z) : Prop :=
  ∃ α ∈ δ, ∃ G ∈ W.U, Matching.Exact α H G

def SmallObject (W : World) (δ x : Z) : Prop :=
  ∃ H ∈ W.U, H.IsTransitive ∧ x ∈ H ∧ W.Short δ H

theorem short_of_card {W : World} (o : W.hasWellOrders) {H : Z} (h : H ∈ W.U)
    (s : H.card < κ) : W.Short (K κ) H := by
  obtain ⟨α,_,f,m⟩ := o H h
  have eq : #(↥α.toZFSet) = #(↥H) := Cardinal.eq.mpr ⟨f⟩
  rw [ZFSet.cardinalMk_coe_sort,ZFSet.cardinalMk_coe_sort,Cardinal.lift_inj,
    Ordinal.card_toZFSet] at eq
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_ord.mpr (eq.trans_lt s)),_,m,
    Matching.exact_table f⟩

end World

namespace Elementary
variable {W V : World} (e : Elementary W V) {δ H : Z}

theorem transitive {A : Z} (m : A ∈ W.U) (t : A.IsTransitive) : (e.j A).IsTransitive := by
  let p : Test 1 := .allIn 0 (.allIn 0 (.mem 0 2))
  have h : ∀ y ∈ e.j A, ∀ x ∈ y, x ∈ e.j A :=
    (e.iff p ![A] (by intro i;fin_cases i;exact m)).mp fun _ b _ c => t.subset_of_mem b c
  exact fun _ b _ c => h _ b _ c

theorem exact_image (d : δ ∈ W.U) (l : δ.IsTransitive) (fix : ∀ α ∈ δ, e.j α = α)
    (m : H ∈ W.U) (s : W.Short δ H) (z : Z) :
    z ∈ e.j H ↔ ∃ y ∈ H, e.j y = z := by
  refine ⟨fun h => ?_,fun ⟨y,b,a⟩ => a ▸ (e.member (World.down m b) m).mp b⟩
  obtain ⟨α,b,G,u,p⟩ := s
  have a := World.down d b
  have q : Matching.Exact (e.j α) (e.j H) (e.j G) :=
    (e.iff Matching.test ![G,α,H] (by intro i; fin_cases i <;> [exact u;exact a;exact m])).mp p
  rw [fix _ b] at q
  obtain ⟨i,j,r,_⟩ := q.2 z h
  obtain ⟨y,t,v,_⟩ := p.1 i j
  have w := (e.edge (World.down a j) (World.down m t) u).mp v
  rw [fix _ (l.subset_of_mem b j)] at w
  obtain ⟨x,_,_,k⟩ := q.1 _ j
  exact ⟨y,t,(k _ ((e.member (World.down m t) m).mp t) w).symm.trans (k z h r)⟩

theorem fixes_object (d : δ ∈ W.U) (l : δ.IsTransitive) (fix : ∀ α ∈ δ, e.j α = α)
    {x : Z} (t : W.SmallObject δ x) : e.j x = x := by
  obtain ⟨H,m,tr,h,s⟩ := t
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    apply ZFSet.ext
    intro z
    have b := World.down m h
    constructor
    · intro a
      have c := (e.transitive m tr).subset_of_mem ((e.member b m).mp h) a
      obtain ⟨y,p,rfl⟩ := (e.exact_image d l fix m s z).mp c
      have n := (e.member (World.down m p) b).mpr a
      rwa [ih y n p]
    intro a
    have c := tr.subset_of_mem h a
    have n := (e.member (World.down m c) b).mp a
    rwa [ih z a c] at n

end Elementary

namespace InternalPower.Source
variable (S : Source κ) (g : S.Listed)

theorem fix_small {x : Z} (m : S.W.SmallObject (K κ) x) : S.j x = x :=
  S.embedding.fixes_object S.k (ZFSet.isOrdinal_toZFSet _).isTransitive
    (fun _ => S.fixes) m

theorem factor_small {x : Z} (m : S.world.SmallObject (S.j (K κ)) x) : S.factor g x = x :=
  (S.kMap g).fixes_object (S.maps S.k) S.image_ordinal.isTransitive
    (fun _ => S.factor_fixes g) m

end InternalPower.Source
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
