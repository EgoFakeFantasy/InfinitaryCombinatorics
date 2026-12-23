import Formalizations.UniversalNull.BoundCodes
import Formalizations.UniversalNull.WideCover

/-! Reading an eventual bound on one small top. The nonempty old list
ensures persistence under all later maps of cuts. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}
variable {F : I → ℕ → Completion (Joint s Ω)}

theorem Prep.ReadDigits.growth {x : ℕ → Completion (Joint s Ω)} {a : ℕ → p.Q}
    {d : Digits (Completion (Joint s Ω))} {t : Digits p.Q}
    (h : p.ReadDigits d t) (r : p.Read B v) (f : ∀ n, p.Read (x n) (a n))
    (g : Growth d B x) : Growth t v a := by
  constructor
  · exact fun j => r.mono (Prep.read_iSup fun n => f (Nat.pair j n)) (g.1 j)
  apply r.disjoint _ g.2
  exact Prep.read_iInf fun l => Prep.read_biSup (fun j => l ≤ j) fun j _ =>
    Prep.read_iSup fun n => (f (Nat.pair j n)).inf
      (Prep.read_biSup (fun m => n < m) fun m _ => h j m)

theorem Prep.mark_bound (room : Room Ω) (watch : p.Read B v)
    (u : DomList F B) (j : p.support.nodes) (k : p.support.graph.main j)
    (e : Nonempty (p.support.graph.items j)) :
    ∃ q, ∃ h : q ≤ p, ∃ a : ℕ → q.Q,
      q.Member (RealFamily.union (oneReal ∘ F)) ((Prep.up h).map v) a ∧
      let i := MarkSupport.embed (Prep.sites h) j
      (q.diagram.cut i).New (q.diagram.top i k) ((Prep.up h).map v) a := by
  obtain ⟨d,test⟩ := p.put_digits (p.digits j k)
  obtain ⟨x,mem,dom⟩ := u.witness d
  obtain ⟨q,h,a,ha⟩ := Prep.read_countable room x p
  let i := MarkSupport.embed (Prep.sites h) j
  have t : q.ReadDigits d (q.digits i k) := by
    rw [← Prep.digits_up h]
    exact test.up h
  let y := (q.diagram.cut i).padded (q.diagram.top i k) ((Prep.up h).map v) a
  have m := Prep.member_of_read (A := RealFamily.union (oneReal ∘ F)) (watch.up h) ha mem
  exact ⟨q,h,y,m.replace (fun n => (combineBits_yes _ _ _ n).symm),
    e,a,.inr (t.growth (watch.up h) ha dom),rfl⟩

theorem high_bound (large : 𝔠 < Order.cof Ω) (read : p.Read B v)
    (u : DomList F B)
    (e : (RealFamily.union (oldNullFamily s Ω)).Evades (ordinaryBound s Ω) B)
    (β : Ω) : Nonempty (HighMember (oneReal ∘ F) p v β) := by
  have room := room_of_cof large
  choose H a b using fun i => (oldNullFamily_null s Ω i).mono (le_top : B ≤ ⊤)
  obtain ⟨w⟩ := Prep.unbounded_witness large read H a b e β
  obtain ⟨q,h,x,m,n⟩ := Prep.mark_bound room (w.read read) u w.j w.main w.fresh.1
  dsimp only at n
  rw [Prep.up_apply] at m n
  obtain ⟨r,t,T,d,g⟩ := Prep.select_any (X := oneReal ∘ F) (a := x) room m
  let i := MarkSupport.embed (Prep.sites h) w.j
  refine ⟨⟨r,t.trans (h.trans w.le),MarkSupport.embed (Prep.sites t) i,w.main,w.high,
    (Prep.up t).map ∘ x,T,d,?_,?_⟩⟩
  · rw [← Prep.up_apply]
    exact g
  rw [← Prep.up_apply]
  exact n.up ((Prep.arrow t).act.mark i) (Prep.up t) ((Prep.arrow t).act.main i w.main).comm

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
