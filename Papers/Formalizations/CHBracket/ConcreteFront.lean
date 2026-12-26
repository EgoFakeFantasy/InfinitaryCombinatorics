import Formalizations.CHBracket.Stitch
import Formalizations.CHBracket.Transfinite
import Formalizations.CHBracket.Transfer

/-!
# The front and transfer hypotheses for the concrete forcing

Both the unrestricted forcing and each terminal cone carry the same
finite operations. The quotient reader is selected globally, before
one knows in which cone the colour reading will take place.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

variable [OrderBot Λ] [WellFoundedLT Λ]

def fronts (D : Λ → Type) [∀ i, Inhabited (D i)] : Fronts (Full D) (Guard Λ) where
  rule := (Plan.fusionRule D).rule
  Face g := Assignment g.1 g.2
  finite _ := inferInstance
  atFace g a p := Plan.face g.1 a p
  sub _ _ p := p.part_le _ _
  keep h a := Plan.Pure.keep h (full a)
  refl := Plan.Pure.refl
  trans := Plan.Pure.trans
  paste _ a p r le := Plan.paste_one p a r le

theorem covers (D : Λ → Type) [∀ i, Inhabited (D i)] : (fronts D).Covers := by
  intro g q t l
  obtain ⟨r,le,u,h⟩ := Plan.predense l g.1 g.2
  refine ⟨r,le,stamp _ u,?_⟩
  change r ≤ Plan.face g.1 (stamp _ u) q
  rwa [Plan.face_stamp]

abbrev Cone (p : Full D) := ↥(Iic p)

def window (p : Full D) : Window (Cone p) (Full D) where
  emb := Subtype.val
  mono _ _ l := l
  refine q r l := ⟨⟨r,l.trans q.property⟩,l,le_rfl⟩

def localRule (p : Full D) : FusionRule (Cone p) (Guard Λ) where
  pure g q r := Plan.Pure g q.val r.val
  sub h := h.sub
  guard goal η hist q := (Plan.fusionRule D).protect goal η (fun i => (hist i).val) q.val
  close := by
    intro goal η l q a b past step
    have old (i) : Fused Plan.Pure q.val (earlier (fun j => (a j).val) i)
        (earlier (fun j => (b j).val) i) (a i).val :=
      ⟨(past i).init,(past i).chain,(past i).keep⟩
    obtain ⟨r,h⟩ := (Plan.fusionRule D).rule.close l q.val
      (fun i => (a i).val) (fun i => (b i).val) old step
    exact ⟨⟨r,h.init.trans q.property⟩,h.init,h.chain,h.keep⟩

def localFront (p : Full D) : Fronts (Cone p) (Guard Λ) where
  rule := localRule p
  Face g := Assignment g.1 g.2
  finite _ := inferInstance
  atFace g a q := ⟨Plan.face g.1 a q.val,(q.val.part_le _ _).trans q.property⟩
  sub _ _ q := q.val.part_le _ _
  keep h a := Plan.Pure.keep h (full a)
  refl g q := Plan.Pure.refl g q.val
  trans := Plan.Pure.trans
  paste _ a q r le := by
    obtain ⟨t,h,k⟩ := Plan.paste_one q.val a r.val le
    exact ⟨⟨t,h.sub.trans q.property⟩,h,k⟩

theorem covers_local (p : Full D) : (localFront p).Covers := by
  intro g q t l
  obtain ⟨r,le,u,h⟩ := covers D g q.val t.val l
  exact ⟨⟨r,le.trans t.property⟩,le,u,h⟩

theorem stitch (p : Full D) : Stitches (system D) ⊥ ⊤ (window p) (localFront p) := by
  intro g q
  obtain ⟨B,hB,fold⟩ := assemble q.val g.1 (n := g.2) (stamp g.1)
    (fun _ _ => stamp_eq) ⊥ (fun _ _ => bot_le)
  refine ⟨_,B,hB.mono ?_,?_⟩
  · rintro _ _ ⟨u,rfl,rfl⟩
    exact (Plan.face_stamp q.val u).symm
  rintro b ⟨y,real⟩
  obtain ⟨r,le,_,ok⟩ := fold b y real
  refine ⟨⟨r,le.sub.trans q.property⟩,le,fun a => ?_⟩
  have l := ok (full a)
  exact l.trans_eq (congrArg b (stamp_full a))

theorem reader {V : Type} (h : Measure V (Full D)) :
    ∃ R : Reader V (Full D), ∀ p, CanRead h R (window p) (localFront p) := by
  let M := (system D).rowMarks h (exactCut D) (ontoCut D)
  obtain ⟨T⟩ := M.coherent_tower
  have : Subsingleton ((system D).P ⊥) := inferInstanceAs (Subsingleton (Plan D ⊥))
  have : Nonempty ((system D).P ⊥) := inferInstanceAs (Nonempty (Plan D ⊥))
  exact ⟨Shape.readMap h (exactCut D) (ontoCut D) T ⊤,
    fun p => canRead_of_stitches (i := ⊥) (j := ⊤) (S := system D) T (stitch p)⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
