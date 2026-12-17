import InfinitaryCombinatorics.Forcing.Boolean.OmegaSplit

/-! Simultaneous splitting on products and small proper steps. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

theorem omega_top {κ : Cardinal} (big : ℵ₁ < κ) (cnt : #(ℕ → B) ≤ κ)
    (s : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) ℵ₁)
    (os : DominatingValue (fun v : ℕ → ℕ → B => ∀ n, InfiniteName (v n)) (fun _ => True)
      (fun v s => ⨅ n, splits (v n) s) ℵ₁)
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ)
    (u : UltraValue B κ) (i : Independent.IndependenceValue B κ) :
    sentence B omegaGap = ⊤ := by
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨P,hP⟩ := U.product_base big cnt s r
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (omegaGap_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,_,P,hP,U.omega_split_at os,U.ultra_at u,U.indep_at (aleph0_lt_aleph_one.trans big) r i⟩

theorem product_omega {J : Type} (big : ℵ₁ < #J) (pow : #J ^ ℵ₀ = #J) :
    sentence (Cohen.Algebra J) omegaGap = ⊤ ∧
    sentence (Random.Product.Algebra J) omegaGap = ⊤ := by
  have cnt := count_sequences (Cohen.size (aleph0_lt_aleph_one.trans big).le pow) pow
  exact ⟨omega_top big cnt (Cohen.splitting big.le)
      (StrongSplitting.omega_splitting (splitter := Cohen.splitter) (fun {_} => Cohen.few_unsplit) big.le)
      (Cohen.reaping big.le pow) (Cohen.ultra big.le pow) (Cohen.independence big.le pow),
    omega_top big (Random.Product.continuum big.le pow).2 (Random.Product.splitting big.le)
      (StrongSplitting.omega_splitting (splitter := Random.Product.splitter)
        (fun {_} => Random.Product.few_unsplit) big.le)
      (Random.Product.reaping big.le pow) (Random.Product.ultra big.le pow)
      (Random.Product.independence big.le pow)⟩

theorem omega_gap_consistent :
    Consistent (YesMetaZFC.SetTheory.Theory.insert omegaGap ZFC) := by
  obtain ⟨I,size,big,nt,_⟩ := Cohen.separation
  have pow : #I ^ ℵ₀ = #I := by
    rw [size,← power_mul,mul_eq_max aleph0_lt_aleph_one.le le_rfl,
      max_eq_left aleph0_lt_aleph_one.le]
  exact zfc_consistent_insert ((product_omega big pow).1.trans_ne top_ne_bot)

theorem proper_omega (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    {P : Type} [Preorder P] [Nonempty P] (proper : ProperOnClub P) (size : #P ≤ 𝔠) :
    sentence (Completion P) omegaCH = ⊤ := by
  obtain ⟨a,u,i⟩ := proper.families_ch size ch
  obtain ⟨r,s,os⟩ := proper.splitting_ch size ch
  have cover : BaireCover (Completion P) ℵ₁ := by
    rw [← ch]
    exact (proper.continuum size).2.2
  refine top_unique (le_of_points fun U _ => (U.sentence_iff _).mp ?_)
  obtain ⟨X,hp⟩ := ZF.exists_powerSet (ZFC.models_zf_l U.models_zfc) (U.proj naturals)
  have cont := U.continuum_of_le hp (U.power_le_of_cover hp cover) r
  rw [Structure.satisfiesSentence_iff]
  intro f
  exact (omegaCH_sat_l U.pairs U.extensional (⟨Fin.elim0,f⟩ : Env U.model 0)).mpr
    ⟨_,_,X,U.first_uncountable s,⟨U.omega_name,hp,cont,U.reaping_at r,U.ultra_at u,
      U.indep_at aleph0_lt_aleph_one r i⟩,U.ad_at a,U.split_at s,U.omega_split_at os⟩

theorem omega_ch_consistent (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    Consistent (YesMetaZFC.SetTheory.Theory.insert omegaCH ZFC) :=
  zfc_consistent_insert ((proper_omega ch MadMiller.properOnClub MadMiller.size).trans_ne top_ne_bot)

end InfinitaryCombinatorics.Forcing.Boolean
