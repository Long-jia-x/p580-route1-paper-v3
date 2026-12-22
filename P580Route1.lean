import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Tactic

/-!
# p580 路线一（Zhao 正则性路线）的可形式化核心

* `Embeds`：树在图中嵌入的定义。
* `tree_two_coloring`：树的二染色，较小色类不超过顶点数的一半。
* `greedy_embed`：最小度不小于 m − 1 的图含每棵 m 顶点树（folklore）。
* `p580_dense_case`：最小度不小于 n/2 − 1 的 n 顶点图含每棵至多 n/2 顶点的树。
* 参数链的单调性引理。
* `N0`：由 Mathlib 显式正则性界定义的主定理阈值。
-/

open SimpleGraph

namespace P580

variable {V W : Type*}

/-- 树 T 到图 G 的嵌入：单射且保边。 -/
def Embeds (G : SimpleGraph V) (T : SimpleGraph W) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ ∀ ⦃a b : W⦄, T.Adj a b → G.Adj (f a) (f b)

/-! ## 引理 1：树的二染色 -/

theorem tree_two_coloring [Fintype W] (T : SimpleGraph W) (hT : T.IsTree) :
    ∃ c : W → Bool, (∀ ⦃a b : W⦄, T.Adj a b → c a ≠ c b) ∧
      2 * (Finset.univ.filter (fun v => c v = true)).card ≤ Fintype.card W := by
  classical
  obtain ⟨col, hcol⟩ := hT.2.isBipartite
  have key : ∀ x y : Fin 2, decide (x = 0) = decide (y = 0) → x = y := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  have hne : ∀ ⦃a b : W⦄, T.Adj a b → decide (col a = 0) ≠ decide (col b = 0) := by
    intro a b hab h
    exact hcol hab (key (col a) (col b) h)
  let A : Finset W := Finset.univ.filter (fun v => decide (col v = 0) = true)
  let B : Finset W := Finset.univ.filter (fun v => decide (col v = 0) = false)
  have hpart : A.card + B.card = Fintype.card W := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset W)) (p := fun v => decide (col v = 0) = true)
    simp only [Finset.card_univ] at h
    have hBeq : (Finset.univ.filter (fun v => ¬(decide (col v = 0) = true))) = B := by
      ext v
      simp [B, Bool.not_eq_true]
    rw [hBeq] at h
    simpa [A] using h
  by_cases hsmall : 2 * A.card ≤ Fintype.card W
  · exact ⟨fun v => decide (col v = 0), fun a b hab => hne hab,
      by simpa [A] using hsmall⟩
  · have hbig : Fintype.card W < 2 * A.card := Nat.lt_of_not_le hsmall
    let c2 : W → Bool := fun v => !(decide (col v = 0))
    have hc2 : ∀ v : W, c2 v = true ↔ decide (col v = 0) = false := by
      intro v
      simp [c2]
    have hc2ne : ∀ ⦃a b : W⦄, T.Adj a b → c2 a ≠ c2 b := by
      intro a b hab h
      exact hne hab (by simpa [c2] using h)
    refine ⟨c2, hc2ne, ?_⟩
    have hcardB : (Finset.univ.filter (fun v => c2 v = true)).card = B.card := by
      have hBeq2 : (Finset.univ.filter (fun v => c2 v = true)) = B := by
        ext v
        simpa [B] using hc2 v
      rw [hBeq2]
    omega

/-! ## 引理 2：贪心嵌入 -/

theorem greedy_embed_aux (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hV : Nonempty V) :
    ∀ (n : ℕ) (W : Type _) [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj],
      Fintype.card W = n → T.IsTree →
      (∀ v : V, n - 1 ≤ G.degree v) → Embeds G T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ T _ hcard hT hdeg
    classical
    by_cases hn : n ≤ 1
    · obtain ⟨v0⟩ := hV
      have hc : Fintype.card W ≤ 1 := by omega
      have hsub : ∀ a b : W, a = b := Fintype.card_le_one_iff.mp hc
      refine ⟨fun _ => v0, fun a b _ => hsub a b, ?_⟩
      intro a b hab
      exact absurd (hsub a b) (T.ne_of_adj hab)
    · have hn' : 1 < n := Nat.lt_of_not_le hn
      have hc : 1 < Fintype.card W := by omega
      haveI : Nontrivial W := by
        obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hc
        exact ⟨a, b, hab⟩
      obtain ⟨w, hw1⟩ := hT.exists_vert_degree_one_of_nontrivial (G := T)
      have hconn := hT.1.induce_compl_singleton_of_degree_eq_one hw1
      rw [degree_eq_one_iff_existsUnique_adj] at hw1
      obtain ⟨u, hwu, huniq⟩ := hw1
      have hune : u ∈ ({w}ᶜ : Set W) := by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (T.ne_of_adj hwu).symm
      have hT' : (T.induce {w}ᶜ).IsTree := ⟨hconn, hT.2.induce {w}ᶜ⟩
      have hcard' : Fintype.card {x : W // x ∈ ({w}ᶜ : Set W)} = n - 1 := by
        have hcompl : Fintype.card {x : W // ¬(x ∈ ({w}ᶜ : Set W))} = 1 := by
          have hcard1 : Fintype.card {x : W // ¬(x ∈ ({w}ᶜ : Set W))}
              = Fintype.card {x : W // x = w} :=
            Fintype.card_congr
              (Equiv.subtypeEquivRight (fun x => by simp))
          rw [hcard1]
          exact Fintype.card_subtype_eq w
        have hmain := Fintype.card_subtype_compl (fun x : W => x ∈ ({w}ᶜ : Set W))
        rw [hcompl] at hmain
        omega
      have hdeg' : ∀ v : V, n - 1 - 1 ≤ G.degree v := by
        intro v
        have h1 := hdeg v
        have h2 := hcard'
        omega
      obtain ⟨f, hf_inj, hf_adj⟩ :=
        ih (n - 1) (by omega) {x : W // x ∈ ({w}ᶜ : Set W)} (T.induce {w}ᶜ) hcard' hT' hdeg'
      have hu_lt : Fintype.card {x : W // x ∈ ({w}ᶜ : Set W)} ≤ G.degree (f ⟨u, hune⟩) := by
        have := hdeg (f ⟨u, hune⟩)
        rw [hcard']
        omega
      have hex : ∃ v : V, G.Adj (f ⟨u, hune⟩) v
          ∧ v ∉ (Finset.univ.image f : Finset V) := by
        by_contra h
        have h' : ∀ v : V, G.Adj (f ⟨u, hune⟩) v → v ∈ (Finset.univ.image f : Finset V) := by
          intro v hv
          by_contra hv'
          exact h ⟨v, hv, hv'⟩
        set S : Finset V := Finset.univ.image f with hS
        have hmem : f ⟨u, hune⟩ ∈ S :=
          Finset.mem_image.mpr ⟨⟨u, hune⟩, Finset.mem_univ _, rfl⟩
        have hsub : G.neighborFinset (f ⟨u, hune⟩) ⊆ S.erase (f ⟨u, hune⟩) := by
          intro v hv
          have hadj : G.Adj (f ⟨u, hune⟩) v := (G.mem_neighborFinset _ _).mp hv
          have hvS : v ∈ S := h' v hadj
          refine Finset.mem_erase.mpr ⟨?_, hvS⟩
          intro hveq
          exact G.irrefl (hveq ▸ hadj)
        have hle : (G.neighborFinset (f ⟨u, hune⟩)).card
            ≤ (S.erase (f ⟨u, hune⟩)).card := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree] at hle
        have hScard : S.card = Fintype.card {x : W // x ∈ ({w}ᶜ : Set W)} :=
          Finset.card_image_of_injective _ hf_inj
        rw [hScard] at hle
        omega
      obtain ⟨vfree, hvfree_adj, hvfree_notin⟩ := hex
      refine ⟨fun x => if h : x ∈ ({w}ᶜ : Set W) then f ⟨x, h⟩ else vfree, ?_, ?_⟩
      · intro a b hab
        change (if h : a ∈ ({w}ᶜ : Set W) then f ⟨a, h⟩ else vfree)
          = (if h : b ∈ ({w}ᶜ : Set W) then f ⟨b, h⟩ else vfree) at hab
        by_cases ha : a ∈ ({w}ᶜ : Set W) <;> by_cases hb : b ∈ ({w}ᶜ : Set W)
        · rw [dif_pos ha, dif_pos hb] at hab
          exact congrArg Subtype.val (hf_inj hab)
        · rw [dif_pos ha, dif_neg hb] at hab
          exact absurd (hab ▸ Finset.mem_image.mpr
            ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩) hvfree_notin
        · rw [dif_neg ha, dif_pos hb] at hab
          exact absurd (hab.symm ▸ Finset.mem_image.mpr
            ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩) hvfree_notin
        · have haw : a = w := by
            by_contra hneq
            exact ha (by simpa using hneq)
          have hbw : b = w := by
            by_contra hneq
            exact hb (by simpa using hneq)
          exact haw.trans hbw.symm
      · intro a b hab
        change G.Adj (if h : a ∈ ({w}ᶜ : Set W) then f ⟨a, h⟩ else vfree)
          (if h : b ∈ ({w}ᶜ : Set W) then f ⟨b, h⟩ else vfree)
        by_cases ha : a ∈ ({w}ᶜ : Set W)
        · by_cases hb : b ∈ ({w}ᶜ : Set W)
          · rw [dif_pos ha, dif_pos hb]
            have hAdj' : (T.induce {w}ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
            exact hf_adj hAdj'
          · have hbw : b = w := by
              by_contra hneq
              exact hb (by simpa using hneq)
            subst hbw
            have hau : a = u := huniq a hab.symm
            subst hau
            rw [dif_pos hune, dif_neg hb]
            exact hvfree_adj
        · have haw : a = w := by
            by_contra hneq
            exact ha (by simpa using hneq)
          have hbu : b = u := huniq b (haw ▸ hab)
          subst hbu
          rw [dif_neg ha, dif_pos hune]
          exact hvfree_adj.symm

/-- 最小度不小于 m − 1 的图含每棵 m 顶点树。 -/
theorem greedy_embed (G : SimpleGraph V) (T : SimpleGraph W) [Fintype V] [Fintype W]
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hV : Nonempty V) (hT : T.IsTree)
    (hdeg : ∀ v : V, Fintype.card W - 1 ≤ G.degree v) : Embeds G T :=
  greedy_embed_aux G hV (Fintype.card W) W T rfl hT hdeg

/-- p580 稠密情形：n 顶点图若每点度至少 n/2 − 1，则含每棵至多 n/2 顶点的树。 -/
theorem p580_dense_case {n m : ℕ} (G : SimpleGraph (Fin n)) (T : SimpleGraph (Fin m))
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hT : T.IsTree) (hm : 2 * m ≤ n)
    (hdeg : ∀ v : Fin n, n ≤ 2 * G.degree v + 2) (hn : 0 < n) : Embeds G T := by
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine greedy_embed G T inferInstance hT ?_
  intro v
  have h := hdeg v
  simp only [Fintype.card_fin]
  omega

/-! ## 引理 3：参数链的单调性 -/

theorem param_rho_chain (r r1 : ℝ) (h : r1 ^ 3 = r) (h0 : 0 < r1) (h1 : r1 < 1) :
    16 * r + 16 * r1 ≤ 32 * r1 := by
  nlinarith [h, pow_pos h0 3, sq_nonneg r1, mul_pos h0 h0]

/-- 由 η ≤ ρ/200 与 3γ ≤ ρ/100 得 8η + 3γ ≤ ρ/20。 -/
theorem param_eta_chain (r e g : ℝ) (hr : 0 < r) (h : e ≤ r / 200) (hg : 3 * g ≤ r / 100) :
    8 * e + 3 * g ≤ r / 20 := by
  have h1 : 8 * e ≤ 8 * (r / 200) := by linarith
  have h2 : 8 * (r / 200) = r / 25 := by ring
  linarith

theorem param_epsilon_chain (d e : ℝ) (hd : 0 < d) (he : 0 ≤ e) (h : 16 * e ≤ d ^ 2) :
    4 * Real.sqrt e ≤ d := by
  have hsq : (4 * Real.sqrt e) ^ 2 ≤ d ^ 2 := by
    have hs := Real.sq_sqrt he
    nlinarith [hs]
  have hnn : 0 ≤ 4 * Real.sqrt e := by positivity
  nlinarith [hsq, hnn, hd]

/-! ## 引理 4：主定理阈值 -/

noncomputable def N0 (ε : ℝ) : ℕ :=
  max 100 (Nat.ceil ((SzemerediRegularity.bound ε 1 : ℝ) / ε) ^ 2)

theorem N0_ge_hundred (ε : ℝ) : 100 ≤ N0 ε :=
  le_max_left _ _

theorem N0_pos (ε : ℝ) : 0 < N0 ε :=
  lt_of_lt_of_le (by norm_num) (N0_ge_hundred ε)

end P580
