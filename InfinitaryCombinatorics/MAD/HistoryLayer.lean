import InfinitaryCombinatorics.MAD.HistoryProtocol

/-!
# One layer of the fixed product

For each countable table of earlier coordinates, only the reports
on the table are read. One table suffices to decide the next question
along the given history. All other tables are either silent or agree.
-/

namespace InfinitaryCombinatorics.MADTheory.History
open Set
universe u
variable {k : Kind} {Q : Type u}

/-- Each table contributes the same number of coordinates. -/
abbrev Slot (B : Type) := B × BitIndex

def Tables (B E : Type) : Prop :=
  ∃ A : B → Set E, (∀ b, (A b).Countable) ∧ ∀ T : Set E, T.Countable → ∃ b, T ⊆ A b

abbrev Layer (D : Q → Test k) (B : Type) := Slot B → Probe k (Message D)

namespace Protocol
variable {D : Q → Test k} {I B : Type} [LinearOrder I] [WellFoundedLT I]
    (P : Protocol D I)

def ValidLayer (i : I) (prev : Iio i → Layer D B) (next : Layer D B) : Prop :=
  ∀ S : Set ℕ, S.Infinite →
    (∀ j b, (prev j b).test.converges S) →
    (∀ j, Reports (prev j) S (P.play S j.val)) →
    (∀ b, (next b).test.converges S) →
      (D (P.play S i).1).limits S (P.play S i).2 ∧ Reports next S (P.play S i)

theorem build_layer (deps : P.CountableHistory) (i : I)
    (tables : Tables B (Iio i × Slot B)) (prev : Iio i → Layer D B) :
    ∃ G : Layer D B, P.ValidLayer i prev G := by
  classical
  obtain ⟨A,count,cover⟩ := tables
  let : ∀ b, Countable (A b) := fun b => (count b).to_subtype
  let idx (b : B) (x : A b) := x.val.1
  let old (b : B) (x : A b) := prev (idx b x) x.val.2
  let fallback := (P.play ∅ i).1
  choose batch spec using fun b : B =>
    compile_decision D (old b) (P.resolve i (idx b)) fallback
  refine ⟨fun s => batch s.1 s.2,?_⟩
  intro S inf oldLim oldMsg newLim
  let h (j : Iio i) := P.play S j.val
  let q := P.ask i h
  let values (b : B) (x : A b) := (old b x).read S
  have legal : P.LegalBefore i h := P.legal_before_play S i
  have agree (b : B) : Matches (D := D) i (idx b) (values b) h :=
    fun x => (oldMsg (idx b x)).2 x.val.2
  have resp (b : B) : Responds D (batch b) S (P.resolve i (idx b) (values b)) :=
    spec b S inf (fun x => oldLim (idx b x) x.val.2) (fun j => newLim (b,j))
  obtain ⟨T,cnt,decides⟩ := deps i h legal
  choose pick msg using fun j : Iio i => (oldMsg j).1
  let loc (j : Iio i) := (j,pick j)
  obtain ⟨b,sub⟩ := cover (loc '' T) (cnt.image loc)
  have request : P.resolve i (idx b) (values b) = some q :=
    P.resolve_of_cover i (idx b) (values b) legal (agree b) decides
      (fun j hj => ⟨⟨loc j,sub (mem_image_of_mem loc hj)⟩,rfl,msg j⟩)
  obtain ⟨t,limit,⟨j,sent⟩,_⟩ := (resp b).2 q request
  have eq : P.play S i = (⟨q,(D q).answer S⟩ : Message D) := P.play_eq S i
  have correct (x : (D q).X) (hx : (D q).limits S x) :
      (⟨q,x⟩ : Message D) = P.play S i :=
    (congrArg (fun z : (D q).X => (⟨q,z⟩ : Message D)) ((D q).answer_eq inf hx).symm).trans eq.symm
  refine ⟨?_,⟨(b,j),sent.trans (congrArg some (correct t limit))⟩,?_⟩
  · rw [eq]
    exact (D q).limits_answer ⟨t,limit⟩
  rintro ⟨b',j'⟩
  rcases P.resolve_sound i (idx b') (values b') legal (agree b') with silent | chosen
  · exact Or.inl ((resp b').1 silent j')
  obtain ⟨x,hx,_,all⟩ := (resp b').2 q chosen
  exact (all j').imp_right fun e => e.trans (congrArg some (correct x hx))

end Protocol
end InfinitaryCombinatorics.MADTheory.History
