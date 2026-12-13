const { chromium } = require(process.env.PLAYWRIGHT || 'playwright-core');
(async () => {
  const browser = await chromium.launch({ executablePath: process.env.CHROME || undefined, args: ['--use-gl=angle','--use-angle=swiftshader','--enable-unsafe-swiftshader','--no-sandbox','--autoplay-policy=no-user-gesture-required'] });
  const page = await browser.newPage({ viewport: { width: Number(process.env.W||1400), height: Number(process.env.H||1000) } });
  page.on('console', m => { if (m.type() === 'error' || m.type()==='warning') { const t=m.text(); if(!/GPU stall|deprecated/.test(t)) console.log('console', m.type(), t.slice(0, 300)); } });
  page.on('pageerror', e => console.log('pageerror', e.message));
  const steps = JSON.parse(process.argv[2]);
  await page.goto((process.env.LAB_URL || 'http://localhost:8765/lab.html') + (process.env.HASH||''));
  await page.waitForTimeout(Number(process.env.WAIT||8000));
  const dump = async (tag) => {
    const v = await page.evaluate(() => [...document.querySelectorAll('#ver li')].map(li => li.querySelector('.st').textContent + ' | ' + li.querySelector('code').textContent + ' | ' + ((li.querySelector('.det')||{}).textContent||'')));
    const l = await page.evaluate(() => [...document.querySelectorAll('#log div')].slice(0,8).map(d=>d.textContent));
    console.log('==', tag); v.forEach(x=>console.log('  V', x)); l.forEach(x=>console.log('  L', x));
  };
  for (const s of steps) {
    if (s.click) await page.click(s.click);
    if (s.check) await page.check(s.check);
    if (s.select) await page.selectOption(s.select[0], s.select[1]);
    if (s.fill) await page.fill(s.fill[0], s.fill[1]);
    if (s.eval) console.log('eval', JSON.stringify(await page.evaluate(s.eval)));
    if (s.wait) await page.waitForTimeout(s.wait);
    if (s.dump) await dump(s.dump);
    if (s.shot) await page.screenshot({ path: s.shot, fullPage: !!s.full });
  }
  await browser.close();
})();
