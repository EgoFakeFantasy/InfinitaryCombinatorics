import SquareLadder

/-! # Completing a coherent system

Below the bound take the whole initial segment. Above it keep every
prescribed row, including those at countable cofinality. Only gaps get
new ladders. No new point of coherence is introduced by those ladders. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ b C G : M.Domain}

theoremₛ whole (Z : M.Models ZF) (bl : M.IsLimitOrdinal b) (bk : M.MemberSubset b κ) :
    ClubIn b b ∧ Short κ b := by
  obtain ⟨f,fn,idf⟩ := fn0_identity_l (ZF.modelsKP Z) b
  have eq a i (ai : Rd_entry_d a i f) : a = i := ((idf a i).mp ai).2
  refine ⟨⟨fun _ h => h,fun x xb => (bl.2.2 x xb).imp fun y h => ⟨h.1,h⟩,
    fun _ ab _ _ => ab⟩,f,fn.mono_target_l bk,?_⟩
  exact fun a b i j ab ai bj => eq a i ai ▸ eq b j bj ▸ ab

set_predicate Fill_d / fill_m (ω κ G b C) in M :=
  ⟪(κ ∉ b ∧ Formula.satisfies_extensionalEq_iff_eq(C,b)) ∨
    (κ ∈ b ∧ (rd_entry0_sat_l(b,C,G) ∨
      ((¬ ∃ D, rd_entry0_sat_l(b,D,G)) ∧ club_sat(C,b) ∧ short_sat(ω,C))))⟫

/-- Missing rows must have countable cofinality. A prescribed row need
only have a prescribed trace at its actual accumulation points. -/
structure Partial (Z : M.Models ZF) (ω κ θ G : M.Domain) : Prop where
  gaps : ∀ b, M.mem b θ → M.IsLimitOrdinal b → M.mem κ b →
    (¬ ∃ D, Rd_entry_d b D G) → M.IsCofinality (pairs Z) ω b
  rows : ∀ b, M.mem b θ → M.IsLimitOrdinal b → M.mem κ b → ∀ C, Rd_entry_d b C G →
    ClubIn C b ∧ Short κ C ∧ ∀ a, Acc C b a →
      M.mem κ a ∧ (∃ D, Rd_entry_d a D G) ∧ ∀ D, Rd_entry_d a D G → Trace C a D

theoremₛ acc_limit (bo : M.IsOrdinal b) {a} (acc : Acc C b a) : M.IsLimitOrdinal a :=
  ⟨bo.mem acc.1,acc.2.1,fun x hx => (acc.2.2 x hx).imp fun _ h => ⟨h.1,h.2.2⟩⟩

theoremₛ filled_row (Z : M.Models ZF) (hw : M.IsOmega ω)
    (ko : M.IsOrdinal κ) (wk : M.MemberSubset ω κ) (p : Partial Z ω κ θ G)
    (bt : M.mem b θ) (bl : M.IsLimitOrdinal b) (row : Fill_d ω κ G b C) :
    ClubIn C b ∧ Short κ C ∧ ∀ a, Acc C b a → ∀ D, Fill_d ω κ G a D → Trace C a D := by
  rcases row with ⟨nk,e⟩ | ⟨kb,bc|⟨_,cl,sh⟩⟩
  · subst C
    have bk : M.MemberSubset b κ := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) bl.1 ko with rfl|l|l
      · exact fun _ h => h
      · exact ko.transitive.memberSubset l
      · exact (nk l).elim
    obtain ⟨cl,sh⟩ := whole Z bl bk
    refine ⟨cl,sh,?_⟩
    intro a acc D ad
    rcases ad with ⟨_,e⟩|⟨ka,_⟩
    · subst D
      exact fun x => ⟨fun h => ⟨bl.1.transitive a acc.1 x h,h⟩,And.right⟩
    · exact (nk (bl.1.transitive a acc.1 κ ka)).elim
  · obtain ⟨cl,sh,trace⟩ := p.rows b bt bl kb C bc
    refine ⟨cl,sh,?_⟩
    intro a acc D ad
    obtain ⟨ka,existsD,cut⟩ := trace a acc
    rcases ad with ⟨nk,_⟩|⟨_,ad|⟨no,_⟩⟩
    · exact (nk ka).elim
    · exact cut D ad
    · exact (no existsD).elim
  · have no := discrete Z hw bl.1 cl.1 cl.2.1 sh
    obtain ⟨f,ff,inc⟩ := sh
    exact ⟨cl,⟨f,ff.mono_target_l wk,inc⟩,fun a ha => (no a ha).elim⟩

theoremₛ complete_rows (h : M.Models ZFC) (hw : M.IsOmega ω)
    (ko : M.IsOrdinal κ) (wk : M.MemberSubset ω κ) (ho : M.IsOrdinal θ)
    (p : Partial (ZFC.models_zf_l h) ω κ θ G) :
    ∃ S F, Limits θ S ∧ ShortSystem κ θ S F ∧
      ∀ b C, Rd_entry_d b C F → Fill_d ω κ G b C := by
  classical
  let Z := ZFC.models_zf_l h
  let I := pairs Z
  obtain ⟨S,lim⟩ := limits Z θ ho
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z θ
  have spec b (bs : M.mem b S) : M.mem b θ ∧ M.IsLimitOrdinal b :=
    ⟨((lim b).mp bs).1,(limit_iff ho ((lim b).mp bs).1).mp ((lim b).mp bs)⟩
  have exist b (bs : M.mem b S) : ∃ C, Fill_d ω κ G b C := by
    by_cases kb : M.mem κ b
    · by_cases has : ∃ C, Rd_entry_d b C G
      · obtain ⟨C,hc⟩ := has
        exact ⟨C,Or.inr ⟨kb,Or.inl hc⟩⟩
      obtain ⟨A,co,count⟩ := (ZF.cf_omega_countable_l I Z hw).mp
        (p.gaps b (spec b bs).1 (spec b bs).2 kb has)
      obtain ⟨C,_,cl,sh,_⟩ := ladder Z hw co count
      exact ⟨C,Or.inr ⟨kb,Or.inr ⟨has,cl,sh⟩⟩⟩
    · exact ⟨b,Or.inl ⟨kb,rfl⟩⟩
  let ρ : Env M 3 := ((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ).push G
  let φ : BinarySchema 3 := { code := closedₛ fill_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read b C : φ.denote ρ b C ↔ Fill_d ω κ G b C :=
    readₛ fill_sat_l Z.1 ((ρ.push b).push C) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨F,fn,rule⟩ := ZFC.uniformize_formula_l I h φ ρ (X := S) (Y := P) (by
    intro b bs
    obtain ⟨C,bc⟩ := exist b bs
    obtain ⟨bt,bl⟩ := spec b bs
    have cl := (filled_row Z hw ko wk p bt bl bc).1
    exact ⟨C,(pow C).mpr fun x hx => ho.transitive b bt x (cl.1 x hx),(read b C).mpr bc⟩)
  have good b C (bc : Rd_entry_d b C F) := (read b C).mp (rule b C bc)
  refine ⟨S,F,lim,⟨P,pow,fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,good⟩
  intro b C bc
  obtain ⟨bt,bl⟩ := spec b (fn.input_mem_of_pairMember bc)
  obtain ⟨cl,sh,trace⟩ := filled_row Z hw ko wk p bt bl (good b C bc)
  refine ⟨cl,sh,fun a ha => ?_⟩
  have at' := ho.transitive b bt a ha.1
  exact ⟨(lim a).mpr ((limit_iff ho at').mpr (acc_limit bl.1 ha)),
    fun D ad => trace a ha D (good a D ad)⟩

/-- Every limit below the Hartogs number of ω admits a ladder.
The filling theorem therefore applies with an empty initial graph. -/
theoremₛ omega (h : M.Models ZFC) (hw : M.IsOmega ω)
    (ht : M.IsHartogsNumber (pairs (ZFC.models_zf_l h)) θ ω) : Holds ω θ := by
  let Z := ZFC.models_zf_l h
  obtain ⟨e,empty,_⟩ := hw.1.1
  have p : Partial Z ω ω θ e := by
    constructor
    · intro b bt bl _ _
      apply (ZF.cf_omega_countable_l (pairs Z) Z hw).mpr
      refine ⟨b,⟨bl,fun _ g => g,?_⟩,(ht.2 b bl.1).mp bt⟩
      exact fun x => ⟨bl.2.2 x,fun ⟨y,yb,xy⟩ => bl.1.transitive y yb x xy⟩
    · rintro b _ _ _ C ⟨q,_,qe⟩
      exact (empty q qe).elim
  obtain ⟨S,F,lim,sq,_⟩ := complete_rows h hw (hw.isOrdinal (ZF.modelsKP Z)) (fun _ g => g) ht.1 p
  exact ⟨S,lim,F,sq⟩

def omega_m : Formula 1 0 :=
  .forallE <| .forallE <|
    .imp (Formula.isOmega (.bound 1)) <|
    .imp (hartogs_m kpair_convention_l .newest (.bound 1)) (square_m (.bound 1) .newest)
derive_free_closed omega_m

def omegaSentence : Sentence := ⟨omega_m,omega_m_freeClosed⟩

theoremₛ omega_models (h : M.Models ZFC) : M.SatisfiesSentence omegaSentence := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  change Formula.satisfies _ omega_m
  simp only [omega_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_isOmega_iff,hartogs_sat_l (pairs Z) Z.1,square_sat Z]
  exact fun _ _ hw ht => omega h hw ht

theoremₛ omega_derives : Derives ZFC omegaSentence :=
  of_models (.zf .extensionality) fun _ => omega_models

/-- Relativize any closed theorem of ZF + V=L at the same sentence. -/
theoremₛ in_L (s : Sentence) (proved : ∀ N : Structure.{0}, N.Models ZFL → N.SatisfiesSentence s) :
    Derives ZF (inL s) := by
  apply of_models .extensionality
  intro N Z
  let K := ZF.models_kpi_l Z
  let L := l_model_l K
  let f := fun _ : FreeVarId => Classical.choice L.nonempty
  have hs := (Structure.satisfiesSentence_iff L s).mp (proved L (l_model_zfl_l Z)) f
  have tr := (l_rel_sat_l K s.1 ⟨Fin.elim0,f⟩).mp hs
  rw [Structure.satisfiesSentence_iff]
  intro g
  exact (Formula.closed_env_l (l_rel_m s.1) (l_rel_closed_l _ s.2)
    (funext fun i => Fin.elim0 i)).mp tr

theoremₛ omega_in_L_derives : Derives ZF (inL omegaSentence) := by
  apply in_L
  intro N h
  have Z : N.Models ZF := ⟨h.1,fun _ hs => h.2 _ (.zf hs)⟩
  exact omega_models (js_zfc_l Z (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Square
